// Exhaustive independent bitmask enumeration. Integer arithmetic throughout.
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

using Mask = unsigned long long;
constexpr int max_d = 32;
struct Geometry {
    int n, t;
    std::vector<int> sizes {1};
    Mask permissible[max_d][max_d]{};
    explicit Geometry(int index) : n(index) {
        for (int d = 2; d < n; ++d)
            if (n % d == 0) sizes.push_back(d);
        t = sizes.size();
        assert(t < max_d);
        for (int i = 1; i < t; ++i)
            for (int j = 1; j < i; ++j)
                for (int k = 0; k < j; ++k) {
                    int a=sizes[i], b=sizes[j], z=sizes[k];
                    if (a%z==0 && b%z==0 && n*z >= a*b)
                        permissible[i][j] |= 1ULL<<k;
                }
    }
    bool possible(Mask selected, int total, int count) const {
        if (count < 2 || total-count+1 < n) return false;
        bool index2 = 2*sizes.back()==n && (selected & (1ULL<<(t-1)));
        if (index2 && total-sizes.back() < n) return false;
        int w[max_d][max_d]{};
        for (Mask a=selected; a; a&=a-1) {
            int i=std::countr_zero(a);
            if (index2 && i<t-1 && sizes[i]%2) return false;
            for (Mask b=selected & ((1ULL<<i)-1); b; b&=b-1) {
                int j=std::countr_zero(b);
                Mask possible_z = permissible[i][j] & ~selected;
                if (!possible_z) return false;
                w[i][j]=w[j][i]=sizes[std::countr_zero(possible_z)];
            }
        }
        // Prim's algorithm adds one set at a time, subtracting a guaranteed intersection.
        int loss[max_d]{};
        Mask remaining=selected;
        int bound=total;
        while (remaining) {
            int v=std::countr_zero(remaining);
            for (Mask b=remaining; b; b&=b-1) {
                int i=std::countr_zero(b);
                if (loss[i]>loss[v]) v=i;
            }
            bound-=loss[v];
            if (bound<n) return false;
            remaining &= ~(1ULL<<v);
            for (Mask b=remaining; b; b&=b-1) {
                int i=std::countr_zero(b);
                loss[i]=std::max(loss[i],w[v][i]);
            }
        }
        return true;
    }
};
// Add the sets of sizes 144 and 240 first. Each further set overlaps
// their union by at least the two pairwise lower bounds minus a gcd.
int anchor_bound(const Geometry& g, Mask mask, int total) {
    auto vertex = [&](int size) {
        auto found = std::find(g.sizes.begin(), g.sizes.end(), size);
        assert(found != g.sizes.end());
        return static_cast<int>(found - g.sizes.begin());
    };
    auto lower = [&](int i, int j) {
        if (i < j) std::swap(i,j);
        Mask choices = g.permissible[i][j] & ~mask;
        assert(choices);
        return g.sizes[std::countr_zero(choices)];
    };

    int a = vertex(144), b = vertex(240);
    Mask anchors = (1ULL<<a) | (1ULL<<b);
    if ((mask & anchors) != anchors) return total;
    int bound = total - lower(a,b);
    for (Mask rest = mask & ~anchors; rest; rest &= rest-1) {
        int k = std::countr_zero(rest);
        int left = lower(a,k), right = lower(b,k);
        int triple = std::gcd(std::gcd(g.sizes[a],g.sizes[b]),g.sizes[k]);
        bound -= std::max({left,right,left+right-triple});
    }
    return bound;
}

int main() {
    uint64_t below720=0,through_tree=0,survivors=0;
    int largest_bound=0, smallest_bound=720;
    for (int n=2; n<=720; ++n) {
        Geometry g(n);
        const Mask limit=1ULL<<(g.t-1);
        int total=0,count=0;
        Mask previous=0;
        for (Mask k=0; k<limit; ++k) {
            // Gray ordering visits each subset exactly once, including the empty subset.
            Mask mask=(k^(k>>1))<<1;
            if (k) {
                Mask changed=mask^previous;
                int v=std::countr_zero(changed);
                int sign=mask&changed ? 1 : -1;
                total+=sign*g.sizes[v];
                count+=sign;
            }
            previous=mask;
            if (!g.possible(mask,total,count)) continue;
            if (n<720) {
                ++survivors;
            } else {
                ++through_tree;
                int bound=anchor_bound(g,mask,total);
                std::cout << "720:";
                for (int i=1; i<g.t; ++i)
                    if (mask & (1ULL<<i)) std::cout << " " << g.sizes[i];
                std::cout << "  bound " << bound << "\n";
                smallest_bound=std::min(smallest_bound,bound);
                largest_bound=std::max(largest_bound,bound);
                if (bound>=n) ++survivors;
            }
        }
        if (n<720) below720+=limit;
        else std::cout << "indices 2..719; subsets " << below720
                       << "\nindex 720; subsets " << limit << "\n";
    }
    std::cout << "index 720; survivors before two-anchor test " << through_tree
              << "\ntwo-anchor bounds " << smallest_bound << ".." << largest_bound
              << "\nindices 2..720; final survivors " << survivors << "\n";
    return survivors==0 ? 0 : 1;
}

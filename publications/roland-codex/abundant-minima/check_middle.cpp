#include <algorithm>
#include <cstdint>
#include <gmpxx.h>
#include <iostream>
#include <stdexcept>
#include <vector>
using Integer = mpz_class;

bool gain_first(Integer p, Integer y, Integer u) {
    Integer p3 = p*p*p, y2 = y*y;
    return (u+1)*p3*y2 > u*(p3+1)*(y2+1);
}

bool gain_second(Integer y, Integer z, Integer t, Integer l) {
    Integer a=y*(y+1), b=z*(z+1), c=t*(t+1);
    return (a+1)*(b+1)*(c+1)*l*l > a*b*c*(l+1)*(l+1);
}

int main() {
    constexpr unsigned int limit=120000000;
    // Use a full integer-indexed array, independent of Python's odd-index wheel.
    std::vector<bool> is_prime(limit+1, true);
    is_prime[0]=is_prime[1]=false;
    for (unsigned int a=2;a<=limit/a;++a)
        if (is_prime[a])
            for (unsigned int b=a*a;b<=limit;b+=a) is_prime[b]=false;
    std::vector<unsigned int> primes;
    std::vector<uint64_t> lo{0}, hi{0};
    constexpr uint64_t scale=1000000000000ULL;
    for (unsigned int a=2;a<=limit;++a) if (is_prime[a]) {
        primes.push_back(a);
        lo.push_back(lo.back()+scale/(a+1));
        hi.push_back(hi.back()+scale/(a-1)+(scale%(a-1)!=0));
    }
    size_t index_l=0,index_u=0, ok=0,short_intervals=0;
    std::cout << "misses";
    for (size_t h=0;primes[h]<400000;++h) {
        unsigned int p=primes[h];
        if (p>=10372) {
            auto v=std::upper_bound(primes.begin(),primes.end(),109*p/100);
            if (v+2>=primes.end() || 100*v[2]>114*p) throw std::runtime_error("short interval");
            ++short_intervals;continue;
        }
        // Monotone pointers: largest admissible length/index and first sufficient length/index.
        while (index_l<primes.size() && hi[index_l+1]-hi[h]<693147180559ULL) ++index_l;
        index_u=std::max(index_u,h+1);
        while (index_u<=primes.size() && lo[index_u]-lo[h]<=693147180560ULL) ++index_u;
        if (index_u>primes.size()) throw std::runtime_error("sieve limit");
        bool found=false;
        if (index_l>h) {
            unsigned long l=primes[index_l-1],u=primes[index_u-1];
            for (size_t k=h+1;k+2<primes.size();++k) {
                unsigned long y=primes[k],z=primes[k+1],t=primes[k+2];
                if (t>=l || Integer(y)*z*t>=Integer(l)*l) break;
                if (p*y<=u || !gain_first(p,y,u)) continue;
                if (gain_second(y,z,t,l)) {found=true;break;}
                // Both the second gain and size only worsen for later triples.
                break;
            }
        }
        if (found) ++ok; else std::cout << " " << p;
    }
    std::cout << "\naccepted " << ok << "\nintervals " << short_intervals << "\n";
}

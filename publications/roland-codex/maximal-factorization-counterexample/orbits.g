# Run from the directory containing atlas-data, after python3 fetch_data.py.
sizes := [540,112,280,324];;
readGenerator := function(i)
    local images, offset, n, input, fields, points;
    images := []; offset := 0;
    for n in sizes do
        input := StringFile(Concatenation("atlas-data/p",String(n),".",String(i)));
        fields := List(Filtered(SplitString(input," \n\r\t",""), x -> x <> ""), Int);
        if fields{[1..4]} <> [12,1,n,1] then Error("Invalid MeatAxe header"); fi;
        points := fields{[5..Length(fields)]};
        if Set(points) <> [1..n] then Error("Invalid permutation"); fi;
        Append(images, List(points, x -> x+offset)); offset := offset+n;
    od;
    return PermList(images);
end;;
overgroup := Group(List([1,2],readGenerator));; simpleGroup := DerivedSubgroup(DerivedSubgroup(overgroup));;
if Size(overgroup) <> 26127360 or Size(simpleGroup) <> 3265920 then Error("Unexpected group order"); fi;
domains := [];; offset := 0;;
for n in sizes do
    O := Orbit(simpleGroup,offset+1);;
    if not IsPrimitive(simpleGroup,O) then Error("Imprimitive constituent"); fi;
    Add(domains,O); offset := offset+n;
od;
if List(domains,Length) <> [540,112,280,162] then Error("Unexpected orbit sizes"); fi;
pairs := [[1,2],[3,4],[1,3],[1,4],[2,3],[2,4]];;
expected := [[60480],[45360],[15120,136080],[19440,68040],[1120,30240],[9072,9072]];;
for i in [1..Length(pairs)] do
    p := pairs[i];;
    K := Stabilizer(simpleGroup,domains[p[1]][1]);;
    lens := SortedList(Length(domains[p[1]]) * List(OrbitsDomain(K,domains[p[2]]),Length));;
    if lens <> expected[i] then Error("Unexpected product orbits"); fi;
    Print(Length(domains[p[1]])," x ",Length(domains[p[2]]),": ",lens,"\n");
od;
Print("All six group products verified.\n");
QUIT_GAP(0);

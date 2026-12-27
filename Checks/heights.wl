Module[{heights={{1,1}}, rows={}, x},
 Do[
  If[MemberQ[{0,4,8,12,20,40,80},k],
   AppendTo[rows,{k,Total[heights[[All,2]]],Total[Times@@@heights]==(3/2)^k,Floor[3(3/2)^k-2]}]];
  x=Flatten[Map[Function[p,With[{v=3p[[1]]/2,m=p[[2]]},
     If[v<=1,{{v,m}},{{1,m},{v-1,m}}]]],heights],1];
  heights=Map[{First[First[#]],Total[#[[All,2]]]}&,GatherBy[x,First]],
 {k,0,80}];rows]

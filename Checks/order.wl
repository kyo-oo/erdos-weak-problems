Module[{h=12,t,s,l,u,p,live,v,bad},
 t=Transpose[NestList[Quotient[3 # + 1,2]&,Range[0,4095],h]];
 s=(2/3)^Range[0,h];
 l=MapIndexed[Max[#1 s]-First[#2]+1&,t];
 u=MapIndexed[Min[(#1+1/2) s]-First[#2]+1&,t];
 live=Select[Range[4096],l[[#]]<u[[#]]&];
 p=Subsets[live,{2}];
 bad=Select[p,Function[q,With[{a=q[[1]],b=q[[2]],k=IntegerExponent[q[[2]]-q[[1]],2]},
 If[EvenQ[t[[a,k+1]]],u[[a]]>l[[b]],u[[b]]>l[[a]]]]]];
 {Length[live],Length[p],Length[bad],Max[u[[live]]-l[[live]]]}]

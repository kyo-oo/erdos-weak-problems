Clear[t,x,y,z,u]; v={x,y}; poly=(x^2+y^2-1)^2+((x-1)^2+y^2-1)^2; obj=8 t poly+x^8+y^8;
rules=Expand[-t D[poly,#]]& /@ v;
red[expr_] := Module[{b=CoefficientRules[Expand[expr],v]},Expand[Total[Function[term,With[{a=First[term],c=Last[term]},Which[a[[1]]>=7,c x^(a[[1]]-7)y^a[[2]] rules[[1]],a[[2]]>=7,c x^a[[1]] y^(a[[2]]-7) rules[[2]],True,c x^a[[1]]y^a[[2]]]]]/@b]]];
basis=Flatten[Table[x^i y^j,{i,0,6},{j,0,6}]];
mat=Table[With[{p=FixedPoint[red,Expand[obj b]]},Flatten[Table[Coefficient[Coefficient[p,x,i],y,j],{i,0,6},{j,0,6}]]],{b,basis}];
cp=Expand[CharacteristicPolynomial[mat,z]];
h=Total[Abs[Last/@CoefficientRules[cp,{t,z}]]];
{Dimensions[mat],Exponent[cp,t],Exponent[cp,z],Length[CoefficientRules[cp,{t,z}]],h,Factor[Coefficient[cp,t,Exponent[cp,t]]],(obj/.{x->1/2,y->Sqrt[3]/2})//Simplify}

LoadPackage("ctbllib");
for nm in ["R(27)","2G2(27)"] do
t:=CharacterTable(nm);
if t<>fail then
 Print(nm," ",Size(t),"\n");
 irr:=Irr(t);
 for c in irr do
  if c[1] = 27^2-27+1 then
    Print(c[1]," values ",Set(List(c)), " rational? ", ForAll(c,x->IsRat(x)),"\n");
    Print(" freq ", List(Set(List(c)),v->[v,Sum(Filtered([1..Length(c)],i->c[i]=v),i->Size(t)/SizesCentralizers(t)[i])/Size(t)]),"\n");
  fi;
 od;
 Print("degrees ", Collected(List(irr,c->c[1])), "\n");
fi;
od;
QUIT;

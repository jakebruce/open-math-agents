import OMAStatements.S_oeis_a290642
open OMA.S_oeis_a290642
namespace N
open Function (update)
open Finset (univ)
open Nat (testBit land lor beq ble add sub div mod)
open Bool (or_eq_true and_eq_true toNat_false toNat_true)
open Finset (mem_union mem_insert card_erase_of_mem)
open List (append_assoc)
abbrev Ua(n:ℕ):=Fin n->Bool
abbrev Ub(n:ℕ):=Finset (Fin n)
abbrev Uc:=Bool×Bool
abbrev D{α:Type*}:α->Bool:=λ_=>false
abbrev Ab:=(false,false)
abbrev Ac:=(false,true)
abbrev Ui:=(true,false)
abbrev Aa:=(true,true)
abbrev K:=false
abbrev Q:=true
abbrev L:=Bool
abbrev Uf:=@Or.inl
abbrev Ae:=@Or.inr
abbrev Ud:=List
abbrev Ue:=Finset
abbrev Z:=Program
abbrev Ug:=Option
abbrev Uh:=State
abbrev T:=@Option.some
abbrev Uj:=@Option.none
lemma Uk{P:Prop}{a b:Bool}(h:a=b):Bool.noConfusionType P a b:=@Bool.noConfusion P a b h
abbrev Ul:=@Finset.mem_filter
abbrev Um:=@Finset.mem_erase
abbrev Un:=@Finset.mem_union
abbrev Uo:=@Finset.mem_univ
abbrev Up:=@Finset.mem_inter
abbrev Uq:=@Finset.card_erase_of_mem
abbrev Us:=@Finset.card_univ
abbrev Ut:=@Finset.card_eq_zero
abbrev Uu:=@Finset.card_pos
abbrev Uv:=@Function.update_of_ne
abbrev Uw:=@Bool.and_eq_true
abbrev Ux:=@Finset.disjoint_insert_left
abbrev Uy:=@Finset.disjoint_union_right
abbrev Uz:=@Finset.disjoint_union_left
abbrev UA:=@Finset.disjoint_right
abbrev UB:=@Finset.disjoint_left
abbrev UC:=@Finset.card_sdiff_add_card_inter
abbrev UD:=@Finset.card_insert_of_notMem
abbrev UE:=@Finset.card_union_of_disjoint
abbrev UF:=@Finset.card_filter_le
abbrev UG:=@Finset.card_le_card
abbrev UH:=@Finset.mem_union_left
abbrev UI:=@Finset.mem_union_right
abbrev UJ:=@Finset.mem_of_mem_erase
abbrev UK:=@Finset.subset_union_left
abbrev UL:=@Finset.subset_union_right
abbrev UM:=@Finset.sdiff_subset
abbrev UN:=@Finset.filter_subset
abbrev UO:=@Finset.erase_subset
abbrev UP:=@Finset.subset_univ
abbrev UQ:=@Finset.add_sum_erase
abbrev UR:=@Finset.sum_congr
abbrev US:=@Bool.eq_true_of_not_eq_false
abbrev UT:=@Bool.eq_false_iff
abbrev UU:=@Bool.and_eq_true_iff
abbrev UV:=@Bool.false_eq_true
abbrev UW:=@Bool.not_true
abbrev UX:=@Bool.not_false
abbrev UY:=@Bool.not_not
abbrev UZ:=@Bool.and_true
abbrev U0:=@Bool.true_and
abbrev U1:=@Bool.false_or
abbrev U2:=@Bool.or_false
abbrev U3:=@Bool.false_and
abbrev U4:=@Bool.and_false
abbrev U5:=@List.mem_cons_of_mem
abbrev U6:=@List.mem_cons_self
abbrev U7:=@List.mem_cons
abbrev U8:=@List.mem_append
abbrev U9:=@List.length_append
abbrev Va:=@List.append_of_mem
abbrev Vb:=@List.mem_map
abbrev Vc:=@List.length_cons
abbrev Vd:=@List.length_nil
abbrev Ve:=@List.mem_reverse
abbrev Vf:=@Option.mem_toFinset
abbrev Vg:=@Option.some.injEq
abbrev Vh:=@Nat.eq_of_beq_eq_true
abbrev Vi:=@Nat.eq_of_testBit_eq
abbrev Vj:=@Nat.zero_testBit
abbrev Vk:=@Nat.zero_le
abbrev Vl:=@Fintype.card_fin
abbrev Vm:=@Prod.ext
abbrev Vn:=@Prod.mk.injEq
abbrev Vo:=@Ne.symm
abbrev Vp:=@beq_iff_eq
abbrev Vq:=@of_decide_eq_true
abbrev Vr:=@decide_eq_true
abbrev Vs:=@cond_false
abbrev Vt:=@cond_true
abbrev Vu:=@if_pos
abbrev Vv:=@if_neg
abbrev Vw:=@congrArg
abbrev Vx:=@absurd
abbrev Vy:=@Bool.xor_comm
abbrev Vz:=@Prod.mk.inj
abbrev VA:=@List.mem_append_left
abbrev VB:=@List.mem_append_right
abbrev VC:=@Finset.ext_iff
abbrev VD:=@Function.update_apply
abbrev VE:=@Nat.testBit_two_pow
abbrev VF:=@Nat.add_comm
abbrev VG:=@decide_eq_true_eq
section LowerBound
def Cu(n:ℕ)(a:0<n):Z n:=λi u v=>if i=⟨0,a⟩then(u=Ab/\v=Ac)\/(u=Ac/\v=Ui)\/(u=Ui/\v=Aa)else u=Ui/\v=Ac
def C2{n:ℕ}(a:0<n)(s:Uh n):ℕ := 2*s.1.toNat+(s.2 ⟨0,a⟩).toNat+3*∑i∈univ.erase ⟨0,a⟩,(s.2 i).toNat
lemma Jq{n:ℕ}(b:0<n){s t:Uh n}(h:Step (Cu n b) s t):C2 b t=C2 b s+1:=by{obtain⟨i,m,a⟩:=h;unfold Cu at m;by_cases f:i=⟨0,b⟩;({subst f;simp only[↓reduceIte]at m;have e:∑j∈univ.erase ⟨0,b⟩,(t.2 j).toNat=∑j∈univ.erase ⟨0,b⟩,(s.2 j).toNat := UR rfl λj o=>by{rw[a j (Um.mp o).1]};unfold C2;rw[e];obtain⟨g,l⟩|⟨g,l⟩|⟨g,l⟩:=m <;> simp[(Vz g).1,(Vz g).2,(Vz l).1,(Vz l).2]<;>omega});{simp only[f,↓reduceIte]at m;obtain⟨g,l⟩:=m;have c:i∈univ.erase ⟨0,b⟩:=Um.mpr ⟨f,Uo i⟩;have e:∑j∈univ.erase ⟨0,b⟩,(t.2 j).toNat=(∑j∈univ.erase ⟨0,b⟩,(s.2 j).toNat)+1:=by{have k:∑j∈(univ.erase ⟨0,b⟩).erase i,(t.2 j).toNat=∑j∈(univ.erase ⟨0,b⟩).erase i,(s.2 j).toNat := UR rfl λj o=>by{rw[a j (Um.mp o).1]};rw[<-UQ _ _ c,<-UQ _ (λj=>(s.2 j).toNat) c,k,(Vz g).2,(Vz l).2];simp[VF]};unfold C2;rw[(Vz g).1,(Vz l).1,(a ⟨0,b⟩ (Vo f)).symm,e];simp;omega}}
lemma GO{n:ℕ}(c:0<n){k:ℕ}{s t:Uh n}(h:PathLength (Cu n c) k s t):C2 c t=C2 c s+k:=by{induction k generalizing s with| zero=>{simp only[PathLength]at h;subst h;omega} | succ k e=>{obtain⟨u,b,a⟩:=h;have:=Jq c b;have:=e a;omega}}
lemma FC{n:ℕ}{P:Z n}{c k2:ℕ}{s u t:Uh n}(e:PathLength P c s u)(g:PathLength P k2 u t):PathLength P (c+k2) s t:=by{induction c generalizing s with| zero=>{simp only[PathLength]at e;subst e;simpa using g} | succ c f=>{obtain⟨w,b,a⟩:=e;rw[Nat.succ_add];exact⟨w,b,f a⟩}}
lemma F2{n:ℕ}(b:0<n)(l:Ua n)(a:l ⟨0,b⟩=K) :
 PathLength (Cu n b) 2 (K,l) (Q,l) :=
 ⟨(K,update l ⟨0,b⟩ Q),⟨⟨0,b⟩,by simp[Cu,a],λ_ c=>by simp[c]⟩,
  ⟨(Q,l),⟨⟨0,b⟩,by simp[Cu,a],λ_ c=>by simp[c]⟩,rfl⟩⟩
lemma Hw{n:ℕ}(b:0<n)(S:Ub n)(f:⟨0,b⟩∉S):PathLength (Cu n b) (3*S.card+2) (K,D) (Q,λi=>decide (i∈S)):=by{induction S using Finset.induction_on with| empty=>{simpa using F2 b (D) rfl} | @insert a S ha ih=>{have c:a≠⟨0,b⟩:=λh=>f (by simp[h]);have e:⟨0,b⟩∉S:=λh=>f (Finset.mem_insert_of_mem h);have g:=FC (k2:=3) (ih e) ⟨(K,λi=>decide (i∈insert a S)),⟨a,by simp[Cu,c,ha],λ_ j=>by simp[j]⟩,F2 b _ (by simp[Vo c,e])⟩;rwa[show 3*(insert a S).card+2=(3*S.card+2)+3 by rw[UD ha];omega]}}
lemma lower_bound{n:ℕ}(l:1<=n):3*n∈AttainableLengths n:=by{have a:0<n:=by{omega};let b:Ub n:=univ.erase ⟨0,a⟩;have e:⟨0,a⟩∉b:=Finset.notMem_erase _ _;have f:b.card=n-1:=by{simp[b,card_erase_of_mem]};have c:PathLength (Cu n a) (3*n) (K,D) (Q,λ_=>Q):=by{have h:=FC (k2:=1) (Hw a b e) ⟨(Q,λ_=>Q),⟨⟨0,a⟩,by simp[Cu,e],λ_ g=>by simp[b,g]⟩,rfl⟩;rwa[show(3*b.card+2)+1=3*n by omega]at h};refine⟨Cu n a,(K,D),(Q,λ_=>Q),c,λj g=>?_⟩;have m:=GO a g;have k:C2 a (K,D)=0:=by{simp[C2]};have i:C2 a (Q,λ_=>Q)=3*n:=by{unfold C2;rw[show ∑_i∈univ.erase (⟨0,a⟩:Fin n),(Q).toNat=n-1 by simp[card_erase_of_mem]];simp;omega};omega}
end LowerBound
section Traces
structure Move (n : ℕ) where
 tid:Fin n
 s1:L
 l1:L
 s2:L
 l2:L
deriving DecidableEq
abbrev VH:=Move
abbrev VI(n:ℕ):=Ud (VH n)
def Ag{n:ℕ}(s:Uh n)(m:VH n):Uh n:=(m.s2,update s.2 m.tid m.l2)
def H{n:ℕ}(P:Z n):Uh n->VI n->Uh n->Prop
 | s,[],t=>s=t
 | s,m::ms,t =>
  s.1=m.s1/\s.2 m.tid=m.l1 /\
  P m.tid (m.s1,m.l1) (m.s2,m.l2) /\
  H P (Ag s m) ms t
lemma AT{n:ℕ}{P a:Z n}(b:∀i u v,P i u v->a i u v){s t:Uh n}{c:VI n}(h:H P s c t):H a s c t:=by{induction c generalizing s with| nil=>{exact h} | cons m l e=>{obtain⟨f,k,j,g⟩:=h;exact⟨f,k,b _ _ _ j,e g⟩}}
lemma Aj{n:ℕ}{P:Z n}{s u t:Uh n}{tr1 tr2:VI n}(a:H P s tr1 u)(h:H P u tr2 t):H P s (tr1++tr2) t:=by{induction tr1 generalizing s with| nil=>{simp only[H]at a;subst a;simpa using h} | cons m i b=>{obtain⟨c,e,g,f⟩:=a;exact⟨c,e,g,b f⟩}}
lemma Ax{n:ℕ}{P:Z n}{s t:Uh n}{a b:VI n}:H P s (a++b) t↔∃u,H P s a u/\H P u b t:=by{constructor;{intro h;induction a generalizing s with| nil=>{exact⟨s,rfl,h⟩} | cons m q f=>{obtain⟨k,g,j,i⟩:=h;obtain⟨u,c,e⟩:=f i;exact⟨u,⟨k,g,j,c⟩,e⟩}};{rintro⟨u,l,o⟩;exact Aj l o}}
lemma Db{n:ℕ}{P:Z n}{k:ℕ}{s t:Uh n}:PathLength P k s t↔∃e:VI n,e.length=k/\H P s e t:=by{constructor;{intro h;induction k generalizing s with| zero=>{simp only[PathLength]at h;exact⟨[],rfl,h⟩} | succ k l=>{obtain⟨u,⟨i,x,c⟩,a⟩:=h;obtain⟨e,g,b⟩:=l a;refine⟨⟨i,s.1,s.2 i,u.1,u.2 i⟩::e,by simp[g],rfl,rfl,x,?_⟩;have v:Ag s ⟨i,s.1,s.2 i,u.1,u.2 i⟩=u:=by{ext j;rfl;{simp only[Ag,update];split_ifs with f;{subst f;rfl};{exact c j f}}};rwa[v]}};{rintro⟨e,rfl,b⟩;induction e generalizing s with| nil=>{simp only[H]at b;exact b} | cons m y l=>{obtain⟨o,q,w,a⟩:=b;refine⟨Ag s m,⟨m.tid,?_,?_⟩,l a⟩;{simpa[Ag,o,q]using w};{intro j r;simp[Ag,r]}}}}
def An{n:ℕ}(P:Z n)(s t:Uh n)(a:VI n):Prop:=H P s a t/\∀tr',H P s tr' t->a.length<=tr'.length
def J{n:ℕ}(tr:VI n):Z n :=
 λi u v=>∃m∈tr,m.tid=i/\(m.s1,m.l1)=u/\(m.s2,m.l2)=v
instance instDecidableUsed {n:ℕ} (tr:VI n) (i:Fin n) (u v:Uc) :
 Decidable (J tr i u v):=by unfold J;infer_instance
lemma Be{n:ℕ}{P:Z n}{s t:Uh n}{e:VI n}(h:H P s e t):∀i u v,J e i u v->P i u v:=by{intro i u v ⟨m,g,c,k,l⟩;induction e generalizing s with| nil=>{cases g} | cons a o j=>{obtain⟨_,_,f,b⟩:=h;obtain rfl|hm':=U7.mp g;subst c k l;exact f;exact j b hm'}}
lemma Ap{n:ℕ}{P:Z n}{s t:Uh n}{c:VI n}(h:H P s c t):H (J c) s c t:=by{have f:∀{e:Uh n}{a:VI n},H P e a t->(∀m∈a,m∈c)->H (J c) e a t:=by{intro e a g b;induction a generalizing e with| nil=>{exact g} | cons m r i=>{obtain⟨j,l,_,o⟩:=g;exact⟨j,l,⟨m,b m U6,rfl,rfl,rfl⟩,i o λx q=>b x (U5 m q)⟩}};exact f h λ_ k=>k}
lemma BP{n:ℕ}{P:Z n}{s t:Uh n}{h:VI n}(a:An P s t h){m:VH n}(o:m∈h):(m.s1,m.l1)≠(m.s2,m.l2):=by{intro b;obtain⟨k,q,rfl⟩:=Va o;obtain⟨u,l,c,f,_,i⟩:=Ax.mp a.1;rw[show Ag u m=u by ext j;simp[Ag,c,(Vz b).1];simp only[Ag,update];split_ifs with g;subst g;rw[f,(Vz b).2];rfl]at i;have e:=a.2 _ (Aj l i);simp only[U9,Vc]at e;omega}
def A1{n:ℕ}(b s:Uh n):Uh n:=(xor b.1 s.1,λi=>xor (b.2 i) (s.2 i))
def Az{n:ℕ}(b:Uh n)(P:Z n):Z n:=λi u v=>P i (xor b.1 u.1,xor (b.2 i) u.2) (xor b.1 v.1,xor (b.2 i) v.2)
def A2{n:ℕ}(b:Uh n)(m:VH n):VH n:=⟨m.tid,xor b.1 m.s1,xor (b.2 m.tid) m.l1,xor b.1 m.s2,xor (b.2 m.tid) m.l2⟩
lemma Cf(a x:L):xor a (xor a x)=x:=by cases a<;>cases x<;>rfl
lemma GD{n:ℕ}(b s:Uh n):A1 b (A1 b s)=s:=by ext i;exact Cf b.1 s.1;exact Cf (b.2 i) (s.2 i)
lemma C0{n:ℕ}(b:Uh n){P:Z n}{s t:Uh n}{a:VI n}(h:H P s a t):H (Az b P) (A1 b s) (a.map (A2 b)) (A1 b t):=by{induction a generalizing s with| nil=>{simp only[H]at h;subst h;rfl} | cons m l c=>{obtain⟨f,g,k,i⟩:=h;refine⟨by simp[A1,A2,f],by simp[A1,A2,g],by simp only[Az,A2,Cf];exact k,?_⟩;rw[show Ag (A1 b s) (A2 b m)=A1 b (Ag s m)by ext j;rfl;simp only[Ag,A1,A2,update];split_ifs with e;subst e;rfl;rfl];exact c i}}
def Aq{n:ℕ}(P:Z n):Z n:=λi u v=>P i v u
def AX{n:ℕ}(m:VH n):VH n:=⟨m.tid,m.s2,m.l2,m.s1,m.l1⟩
lemma Bk{n:ℕ}{P:Z n}{s t:Uh n}{a:VI n}(h:H P s a t):H (Aq P) t (a.reverse.map AX) s:=by{induction a generalizing s with| nil=>{simp only[H]at h;subst h;rfl} | cons m k b=>{obtain⟨e,i,g,f⟩:=h;rw[List.reverse_cons,List.map_append];refine Aj (b f) ?_;refine⟨rfl,?_,g,?_⟩;{simp[Ag,AX]};{ext j;{simp[Ag,AX,e]};{simp only[Ag,AX,update];split_ifs with c;{subst c;exact i.symm};{rfl}}}}}
lemma ES{n:ℕ}{P:Z n}{s t:Uh n}{e:VI n}(h:An P s t e):An (Aq P) t s (e.reverse.map AX):=by{refine⟨Bk h.1,λtr' htr'=>?_⟩;have a:=Bk htr';have b:Aq (Aq P)=P:=rfl;rw[b]at a;have c:=h.2 _ a;simpa using c}
def AL{n:ℕ}(s:Uh n):Uh n:=(!s.1,s.2)
def AG{n:ℕ}(P:Z n):Z n:=λi u v=>P i (!u.1,u.2) (!v.1,v.2)
def AH{n:ℕ}(m:VH n):VH n:=⟨m.tid,!m.s1,m.l1,!m.s2,m.l2⟩
lemma BV{n:ℕ}{P:Z n}{s t:Uh n}{b:VI n}(h:H P s b t):H (AG P) (AL s) (b.map AH) (AL t):=by{induction b generalizing s with| nil=>{simp only[H]at h;subst h;rfl} | cons m j c=>{obtain⟨e,i,g,f⟩:=h;refine⟨by simp[AL,AH,e],i,?_,?_⟩;{simp only[AG,AH,UY];exact g};{have a:Ag (AL s) (AH m) = AL (Ag s m):=rfl;rw[a];exact c f}}}
lemma Ba{n:ℕ}{P:Z n}{s t:Uh n}{b:VI n}(h:An P s t b):An (AG P) (AL s) (AL t) (b.map AH):=by{refine⟨BV h.1,λtr' htr'=>?_⟩;have a:=BV htr';have f:AG (AG P)=P:=by{funext i u v;simp[AG]};have e:AL (AL s)=s:=by{cases s;simp[AL]};have c:AL (AL t)=t:=by{cases t;simp[AL]};rw[f,e,c]at a;simpa using h.2 _ a}
end Traces
section Pumps
def Ai(E:(Uc)->(Uc)->Prop)(d a:L):Prop:=E (d,a) (!d,a)
def Af(E:(Uc)->(Uc)->Prop)(d:L):Prop:=E (d,K) (!d,Q)/\E (d,Q) (!d,K)
def AU(E:(Uc)->(Uc)->Prop)(d a:L):Prop:=E (d,a) (d,!a)/\E (d,!a) (!d,a)
def A3(E:(Uc)->(Uc)->Prop)(d a:L):Prop:=E (d,a) (!d,!a)/\E (!d,!a) (!d,a)
def Ak(E:(Uc)->(Uc)->Prop)(d a:L):Prop:=Ai E d a\/AU E d a\/A3 E d a
def AO(E:(Uc)->(Uc)->Prop)(d:L):Prop:=(∃a:L,Ak E d a)\/Af E d
lemma E0{E:(Uc)->(Uc)->Prop}{d:L}:AO (λu v=>E (!u.1,u.2) (!v.1,v.2)) d↔AO E (!d):=by{simp only[AO,Ak,Ai,Af,AU,A3,UY]}
inductive PumpKind
 | pres1 (a:L)
 | alt1
 | pres2A (a:L)
 | pres2B (a:L)
deriving DecidableEq
def PumpKind.cost:PumpKind->ℕ
 | .pres1 _=>1
 | .alt1=>1
 | .pres2A _=>2
 | .pres2B _=>2
def PumpKind.isAlt:PumpKind->L
 | .alt1=>Q
 | _=>K
def PumpKind.activeBit:PumpKind->Ug L
 | .pres1 a=>T a
 | .alt1=>Uj
 | .pres2A a=>T a
 | .pres2B a=>T a
structure PumpSpec (n : ℕ) (P : Z n) (d : L) where
 tid:Fin n
 kind:PumpKind
 valid:match kind with
  | .pres1 a=>Ai (P tid) d a
  | .alt1=>Af (P tid) d
  | .pres2A a=>AU (P tid) d a
  | .pres2B a=>A3 (P tid) d a
abbrev VJ:=PumpSpec
lemma ET{n:ℕ}{P:Z n}{d a:L}(p:VJ n P d)(i:p.kind.activeBit=T a){s:Uh n}(k:s.1=d)(g:s.2 p.tid=a):∃tr:VI n,tr.length=p.kind.cost/\H P s tr (!d,s.2):=by{have c:∀l:Ua n,(∀j≠p.tid,l j=s.2 j)->(!d,update l p.tid a)=(!d,s.2):=λl h=>by{ext j;rfl;simp only[update];split_ifs with f;subst f;exact g.symm;exact h j f};cases e:p.kind with| alt1=>{simp[PumpKind.activeBit,e]at i} | pres1 a'=>{simp[PumpKind.activeBit,e]at i;subst a';have b:=p.valid;simp only[e]at b;exact⟨[⟨p.tid,d,a,!d,a⟩],rfl,k,g,b,c s.2 λ_ _=>rfl⟩} | pres2A a'=>{simp[PumpKind.activeBit,e]at i;subst a';have b:=p.valid;simp only[e]at b;exact⟨[⟨p.tid,d,a,d,!a⟩,⟨p.tid,d,!a,!d,a⟩],rfl,k,g,b.1,rfl,by simp[Ag],b.2,c _ λj f=>by simp[Ag,Function.update_of_ne f]⟩} | pres2B a'=>{simp[PumpKind.activeBit,e]at i;subst a';have b:=p.valid;simp only[e]at b;exact⟨[⟨p.tid,d,a,!d,!a⟩,⟨p.tid,!d,!a,!d,a⟩],rfl,k,g,b.1,rfl,by simp[Ag],b.2,c _ λj f=>by simp[Ag,Function.update_of_ne f]⟩}}
lemma GP{n:ℕ}{P:Z n}{d:L}(p:VJ n P d)(a:p.kind=.alt1){s:Uh n}(e:s.1=d):∃tr:VI n,tr.length=1/\H P s tr (!d,update s.2 p.tid (!(s.2 p.tid))):=by{have b:=p.valid;simp only[a]at b;refine⟨[⟨p.tid,d,s.2 p.tid,!d,!(s.2 p.tid)⟩],rfl,e,rfl,?_,rfl⟩;cases c:s.2 p.tid;{simpa using b.1};{simpa using b.2}}
end Pumps
section Case1
def Move.is00{n:ℕ}(m:VH n):L:=!m.s1&&!m.s2
def Move.is11{n:ℕ}(m:VH n):L:=m.s1&&m.s2
def Move.is01{n:ℕ}(m:VH n):L:=!m.s1&&m.s2
def Move.is10{n:ℕ}(m:VH n):L:=m.s1&&!m.s2
def Move.isNonFlip{n:ℕ}(m:VH n):L:=m.s1==m.s2
def AN{n:ℕ}(i:Fin n)(a:VI n):VI n:=a.filter (λm=>decide (m.tid=i))
@[local simp] lemma CE{n:ℕ}(i:Fin n)(a b:VI n) :
 AN i (a++b)=AN i a++AN i b:=by simp[AN]
lemma BB{n:ℕ}{i:Fin n}{a:VI n}{m:VH n} :
 m∈AN i a↔m∈a/\m.tid=i:=by simp[AN]
def AP{n:ℕ}(P:Z n)(i:Fin n):L->VI n->L->Prop
 | l0,[],l1=>l0=l1
 | l0,m::ms,l1 =>
  m.tid=i/\m.l1=l0/\P i (m.s1,m.l1) (m.s2,m.l2)/\AP P i m.l2 ms l1
lemma CT{n:ℕ}{P:Z n}{i:Fin n}{a b c:L}{f g:VI n}(e:AP P i a f b)(j:AP P i b g c):AP P i a (f++g) c:=by{induction f generalizing a with| nil=>{subst e;exact j} | cons _ _ h=>{exact⟨e.1,e.2.1,e.2.2.1,h e.2.2.2⟩}}
lemma Bq{n:ℕ}{P:Z n}{i:Fin n}{a c:L}{g j:VI n}:AP P i a (g++j) c↔∃b,AP P i a g b/\AP P i b j c:=by{constructor;{intro h;induction g generalizing a with| nil=>{exact⟨a,rfl,h⟩} | cons _ _ k=>{obtain⟨b,e,f⟩:=k h.2.2.2;exact⟨b,⟨h.1,h.2.1,h.2.2.1,e⟩,f⟩}};{rintro⟨_,e,f⟩;exact CT e f}}
lemma AM{n:ℕ}{P:Z n}{s t:Uh n}{b:VI n}(h:H P s b t)(i:Fin n):AP P i (s.2 i) (AN i b) (t.2 i):=by{induction b generalizing s with| nil=>{subst h;rfl} | cons m j c=>{obtain⟨_,g,f,e⟩:=h;have:=c e;by_cases a:m.tid=i;{subst a;simp only[AN,List.filter_cons,decide_true,↓reduceIte];exact⟨rfl,g.symm,f,by simpa[AN,Ag]using this⟩};{simpa[AN,a,Ag,Vo a]using this}}}
lemma Cs{n:ℕ}(p:VH n->L)(a:VI n):∑i:Fin n,(AN i a).countP p=a.countP p:=by{induction a with| nil=>{simp[AN]} | cons m b c=>{rw[List.countP_cons,<-c,UR rfl λi _ => show(AN i (m::b)).countP p=(if i=m.tid then(if p m then 1 else 0)else 0)+(AN i b).countP p from if h:m.tid=i then by subst h;simp[AN,List.countP_cons,VF]else by simp[AN,h,Vo h]];simp[Finset.sum_add_distrib,VF]}}
lemma F3{n:ℕ}(a:VI n):∑i:Fin n,(AN i a).length=a.length:=by{simpa[List.countP_true]using Cs (λ_=>Q) a}
lemma CK{n:ℕ}{P:Z n}{s t:Uh n}{b:VI n}(h:H P s b t):(b.countP (·.is01):ℤ)-(b.countP (·.is10):ℤ)=(t.1.toNat:ℤ)-(s.1.toNat:ℤ):=by{induction b generalizing s with| nil=>{subst h;simp} | cons m i e=>{obtain⟨f,_,_,a⟩:=h;have c:=e a;simp only[Ag]at c;cases g:m.s1<;>cases j:m.s2<;>simp_all [Move.is01,Move.is10]<;>omega}}
lemma DD{n:ℕ}(b:Uh n){P:Z n}{s t:Uh n}{c:VI n}(h:An P s t c):An (Az b P) (A1 b s) (A1 b t) (c.map (A2 b)):=by{refine⟨C0 b h.1,λtr' htr'=>?_⟩;have a:=C0 b htr';rw[show Az b (Az b P)=P by funext i u v;simp[Az],GD,GD]at a;simpa using h.2 _ a}
section Case1Int
open List Function
abbrev Ci(n:ℕ):=VI n
abbrev Dc{n:ℕ}(tr:Ci n):Prop:=∀j:Fin n,¬AO (J tr j) true
variable {n : ℕ} {P : Z n} {s0 t : Uh n} {tr : Ci n}
lemma DE{m:VH n}(h:m.is10=Q):m.s1=Q/\m.s2=K:=by cases m;simp_all [Move.is10]
lemma F4{m:VH n}(h:m.is01=Q):m.is10=K:=by cases m;simp_all [Move.is01,Move.is10]
lemma Dp{m:VH n}(h:m.is10=Q):m.is01=K:=by cases m;simp_all [Move.is01,Move.is10]
lemma Lh{i:Fin n}(x:L){u v:Uh n}(h:H P u tr v)(a:∀m∈tr,m.tid≠i):H P (u.1,update u.2 i x) tr (v.1,update v.2 i x):=by{induction tr generalizing u with| nil=>{subst h;rfl} | cons m l c=>{obtain⟨f,g,k,j⟩:=h;have b:=a m mem_cons_self;exact⟨f,by simp[update,b,g],k,by{simpa[Ag,update_comm b.symm]using c j λy e=>a y (mem_cons_of_mem m e)}⟩}}
lemma Dd{i:Fin n}{a b:Ci n}{m:VH n}(c:AN i tr=a++m::b):∃p q,tr=p++m::q/\AN i p=a/\AN i q=b:=by{induction tr generalizing a with| nil=>{simp[AN]at c} | cons x k g=>{simp only[AN,filter_cons]at c;by_cases h:x.tid=i;{simp only[h,decide_true,↓reduceIte]at c;cases a with| nil=>{obtain⟨rfl,rfl⟩:=cons.inj c;exact⟨[],k,rfl,rfl,rfl⟩} | cons _ l=>{obtain⟨rfl,j⟩:=cons.inj c;obtain⟨p,q,rfl,e,f⟩:=g j;exact⟨x::p,q,rfl,by simpa[AN,h]using e,f⟩}};{simp only[h,decide_false,UV,↓reduceIte]at c;obtain⟨p,q,rfl,e,f⟩:=g c;exact⟨x::p,q,rfl,by simpa[AN,h]using e,f⟩}}}
lemma GQ(h:An P s0 t tr)(a:Dc tr){m:VH n}(b:m∈tr)(f:m.is01=K):m.l2=!m.l1:=by{have i:=BP h b;have k:J tr m.tid (m.s1,m.l1) (m.s2,m.l2):=⟨m,b,rfl,rfl,rfl⟩;have:=a m.tid;cases c:m.s1<;>cases j:m.s2<;>cases g:m.l1<;>cases e:m.l2 <;> simp_all [Move.is01,AO,Ak,Ai]}
lemma LK{E:Uc->Uc->Prop}(f:¬AO E Q){b e a c l:L}(i:E (b,l) (e,!l))(k:E (a,!l) (c,l))(h:(!b&&e)=K)(g:(!a&&c)=K)(j:b≠e\/a≠c):False:=by{apply f;cases b<;>cases e<;>cases a<;>cases c<;>cases l <;> simp_all [AO,Ak,AU,A3,Af,Bool.exists_bool]}
def D5(q:Ci n):Prop:=∀a m1 m2 b,q=a++m1::m2::b->m1.is01=K->m2.is01=Q
lemma IA{m:VH n}{c:Ci n}(h:D5 (m::c)):D5 c:=λa x y b e=>h (m::a) x y b (by simp[e])
lemma IB{f c:Ci n}(h:D5 (f++c)):D5 f:=λa x y b e=>h a x y (b++c) (by simp[e,append_assoc])
lemma Ka{f c:Ci n}(h:D5 (f++c)):D5 c:=λa x y b e=>h (f++a) x y b (by simp[e,append_assoc])
lemma Ks{c g:Ci n}(h:∀m∈c,m.is01=Q)(l:D5 g):D5 (c++g):=by{induction c with| nil=>{exact l} | cons z o i=>{intro a x y b e f;cases a with| nil=>{obtain⟨rfl,_⟩:=cons.inj e;exact Vx (h z mem_cons_self) (by simp[f])} | cons _ j=>{exact i (λm k=>h m (mem_cons_of_mem _ k)) j x y b (cons.inj e).2 f}}}
lemma Hh(s:An P s0 t tr)(f:Dc tr)(i:Fin n):D5 (AN i tr):=by{intro a m1 m2 b c l;have j:=AM s.1 i;rw[c]at j;obtain⟨_,_,o,_,_,y,e,_,_⟩:=Bq.mp j;have k:=(BB.mp (by rw[c];simp:m1∈AN i tr)).1;have z:=(BB.mp (by rw[c];simp:m2∈AN i tr)).1;by_contra h2ne;have w:=UT.mpr h2ne;have h:=GQ s f k l;have r:m2.l2=m1.l1:=by{rw[GQ s f z w,e,h,UY]};by_cases Y:m1.s1=m1.s2/\m2.s1=m2.s2;{obtain⟨af,aa,rfl,_,hr⟩:=Dd c;obtain⟨ab,X,rfl,V,_⟩:=Dd (a:=[]) hr;obtain⟨u,A,G,O,_,U⟩:=Ax.mp s.1;obtain⟨v,q,R,_,_,g⟩:=Ax.mp U;have x:=Lh (i:=i) m1.l1 q λm hm he=>by{have:=BB.mpr ⟨hm,he⟩;rw[V]at this;cases this};rw[show((Ag u m1).1,update (Ag u m1).2 i m1.l1)=u from Vm (by simp[Ag,G,Y.1]) (by simp only[Ag,o,update_idem,<-O,update_eq_self]),show(v.1,update v.2 i m1.l1)=Ag v m2 from Vm (by simp[Ag,R,Y.2]) (by simp only[Ag,y,r])]at x;have S:=s.2 _ (Aj (Aj A x) g);simp only[length_append,length_cons]at S;omega};{exact LK (f i) ⟨m1,k,o,rfl,by rw[h]⟩ ⟨m2,z,y,by rw[e,h],by rw[r]⟩ l w (by tauto)}}
lemma Jr{q:Ci n}(b:D5 q):q.length<=2*q.countP (·.is01)+q.head?.elim 0 (λm=>(!m.is01).toNat)/\q.countP (·.is10)<=q.countP (·.is01)+q.head?.elim 0 (λm=>m.is10.toNat):=by{induction q with| nil=>{simp} | cons m f g=>{obtain⟨c,e⟩:=g (IA b);cases h:m.is01;({cases f with| nil=>{cases a:m.is10<;>simp[h,a]} | cons m' ms'=>{have h':=b [] m m' ms' rfl h;simp only[head?_cons,Option.elim_some,h',F4 h',UW,toNat_false,Nat.add_zero]at c e;cases a:m.is10<;>simp only[length_cons,countP_cons,head?_cons,Option.elim_some,h,a,UX,toNat_true,toNat_false,UV,↓reduceIte]at c e ⊢<;>omega}});{cases f with| nil=>{simp[h,F4 h]} | cons m' ms'=>{cases i:m'.is01<;>cases j:m'.is10<;>simp[h,F4 h,i,j]at c e ⊢<;>omega}}}}
lemma IC{α : Type*}(f:α->ℕ)(a:Fin n->α)(i:Fin n)(v:α):(∑j,f (update a i v j))+f (a i)=(∑j,f (a j))+f v:=by{rw[<-UQ _ _ (Uo i),<-UQ _ (λj=>f (a j)) (Uo i),UR rfl λj b=>show f (update a i v j)=f (a j)by simp[(Finset.mem_erase.mp b).1]];simp;omega}
def MD(a:Fin n->Ci n):Prop:=(∃i m ms,a i=m::ms/\m.is01=Q)\/(∀i m ms,a i=m::ms->m.s1=Q->m.is10=Q/\ms=[])
lemma Li{l1:Ua n}:∀r (s:L) (A:Ua n) (c:Fin n->Ci n),(∑i,(c i).length)=r->(∀i,AP P i (A i) (c i) (l1 i))->(∀i,D5 (c i))->(∑i,(c i).countP (·.is10))=(∑i,(c i).countP (·.is01))+s.toNat->(s=K->MD c)->∃tr:Ci n,tr.length=r/\H P (s,A) tr (K,l1):=by{intro r;induction r with| zero=>{intro s A c hK v _ l _;have x:∀j,c j=[]:=λj=>length_eq_zero_iff.mp (Finset.sum_eq_zero_iff.mp hK j (Uo j));cases s;{exact⟨[],rfl,by rw[show A=l1 from funext λj=>by simpa[x j,AP]using v j];rfl⟩};{simp[x]at l}} | succ r ih=>{intro s A c hK v q l hg;(have⟨i,m,f,g,U,hg'⟩:∃i m f,c i=m::f/\m.s1=s/\(m.s2=K->MD (update c i f)):=by{by_cases w:∃i m f,c i=m::f/\m.s1=s/\m.s2=s;{obtain⟨i,m,f,g,y,o⟩:=w;refine⟨i,m,f,g,y,λX=>?_⟩;have V:s=K:=o.symm.trans X;subst V;cases S:f with| cons a b=>{exact Uf ⟨i,a,b,by simp,q i [] m a b (by rw[g,S];rfl) (by simp[Move.is01,o])⟩} | nil=>{refine(hg rfl).elim (λ⟨j,a,b,k,ha⟩=>Uf ⟨j,a,b,?_,ha⟩) (λY=>Ae λj a b k h=>if e:j=i then by subst e;simp at k else Y j a b (by simpa[e]using k) h);simp[show j≠i from λe=>by subst e;rw[g]at k;cases k;simp[Move.is01,o]at ha,k]}};{push Not at w;cases s;({by_cases R:∃i m f,c i=m::f/\m.is01=Q;{obtain⟨i,m,f,g,h⟩:=R;simp only[Move.is01,and_eq_true,Bool.not_eq_true']at h;exact⟨i,m,f,g,h.1,by simp[h.2]⟩};{push Not at R;exfalso;have Y:=(hg rfl).elim (λ⟨j,a,b,g,h⟩=>Vx h (R j a b g)) id;(have ad:=Finset.sum_le_sum λj (_:j∈univ)=>show(c j).length+(c j).countP (·.is01)<=(c j).countP (·.is10)by{cases g:c j with|nil=>simp | cons a b =>{(obtain⟨h,rfl⟩:=Y j a b g (US λy=>by cases o:a.s2<;>[exact Vx o (w j a b g y);exact R j a b g (by simp[Move.is01,y,o])]));simp[h,Dp h]}});rw[Finset.sum_add_distrib]at ad;simp at l;omega}});{by_cases o:∃i m f,c i=m::f/\m.is10=Q/\f≠[];{obtain⟨i,m,f,g,h,aa⟩:=o;exact⟨i,m,f,g,(DE h).1,λ_=>by cases S:f with|nil=>exact Vx S aa | cons a b=>exact Uf ⟨i,a,b,by simp,q i [] m a b (by rw[g,S];rfl) (Dp h)⟩⟩};{push Not at o;have⟨i,m,f,g,h⟩:∃i m f,c i=m::f/\m.is10=Q:=by{by_contra hno;push Not at hno;have:=Finset.sum_le_sum λj (_:j∈univ)=>show(c j).countP (·.is10)<=(c j).countP (·.is01)by{have G:=(Jr (q j)).2;cases g:c j with| nil=>{simp} | cons a b=>{rw[g]at G;simpa[UT.mpr (hno j a b g)]using G}};simp at l;omega};have:=o i m f g h;subst this;refine⟨i,m,[],g,(DE h).1,λ_=>Ae λj a b k y=>?_⟩;rw[Uv (show j≠i from λe=>by subst e;simp at k)]at k;(have z:a.is10=Q:=by{cases O:a.s2<;>[simp[Move.is10,y,O];exact Vx O (w j a b k y)]});exact⟨z,o j a b k z⟩}}}});have G:=v i;rw[g]at G;obtain⟨ht,ae,aj,ai⟩:=G;have hl':=IC length c i f;simp[g]at hl';have ah:=IC (countP (·.is10)) c i f;rw[g,countP_cons]at ah;have ab:=IC (countP (·.is01)) c i f;rw[g,countP_cons]at ab;(obtain⟨tr',af,htr'⟩:=ih m.s2 (update A i m.l2) (update c i f) (by omega) (λj=>if h:j=i then by subst h;simpa using ai else by simpa[h]using v j) (λj=>if h:j=i then by subst h;simp only[update_self];exact IA (g▸q j)else by simpa[h]using q j) (by cases y:m.s1<;>cases o:m.s2<;>simp_all [Move.is10,Move.is01]<;>omega) hg');exact⟨m::tr',by simp[af],U.symm,ht▸ae.symm,ht▸aj,by rw[Ag,ht];exact htr'⟩}}
lemma Kb{l a e:Ci n}{u v:Uh n}(y:tr=l++a++e)(z:An P s0 t tr)(r:Dc tr)(k:H P s0 l u)(f:H P u a v)(g:H P v e t)(G:u.1=Q)(O:v.1=K){x:Fin n}(b:Ci n)(m:AP P x (u.2 x) b (v.2 x))(j:D5 b)(s:(b.countP (·.is01):ℤ)-(b.countP (·.is10):ℤ)=((AN x a).countP (·.is01):ℤ)-((AN x a).countP (·.is10):ℤ))(U:b.length<(AN x a).length):False:=by{subst y;cases u with|mk X V=>cases v with|mk Y vl =>{simp only at G O;subst G O;let c:=update (λi=>AN i a) x b;have R:=CK f;simp at R;have w:=IC (countP (·.is10)) (λi=>AN i a) x b;have o:=IC (countP (·.is01)) (λi=>AN i a) x b;rw[Cs]at w o;obtain⟨mid',hl',hm'⟩:=Li _ Q V c rfl (λi=>if h:i=x then by subst h;simpa[c]using m else by simpa[c,h]using AM f i) (λi=>if h:i=x then by subst h;simpa[c]using j else by{have A:=Hh z r i;simp only[CE]at A;simpa[c,h]using Ka (IB A)}) (by dsimp only[c,toNat_true];omega) (by simp);have q:=z.2 _ (Aj (Aj k hm') g);have S:=IC length (λi=>AN i a) x b;rw[F3]at S;dsimp only[c]at hl';simp only[length_append]at q;omega}}
def FD(tr:Ci n)(i:Fin n)(b:L):Prop:=∃m∈AN i tr,m.is10=Q/\m.l1=b
def Move.c5_j(b:L)(m:VH n):L:=m.is01&&(m.l1==b)&&(m.l2==!b)
def Move.c5_jeq(m:VH n):L:=m.is01&&(m.l1==m.l2)
def D6(n:ℕ):Uh n:=(Q,λ_=>Q)
def D7(m:VH n):VH n:=A2 (D6 n) (AX m)
def E3(tr:Ci n):Ci n:=tr.reverse.map D7
lemma Kc(h:An P s0 t tr):An (Az (D6 n) (Aq P)) (A1 (D6 n) t) (A1 (D6 n) s0) (E3 tr):=by{have a:=DD (D6 n) (ES h);rwa[map_map]at a}
lemma Kd(i:Fin n)(tr:Ci n):AN i (E3 tr)=E3 (AN i tr):=by simp only[AN,E3,filter_map,filter_reverse];rfl
lemma Gk(m:VH n):(D7 m).l1=!m.l2/\(D7 m).is00=m.is11/\(D7 m).is10=m.is10/\(D7 m).c5_j false=m.c5_j false/\(D7 m).c5_jeq=m.c5_jeq:=by{cases m with| mk _ a b c d=>{cases a<;>cases b<;>cases c<;>cases d<;>simp[D7,A2,AX,D6,Move.is00,Move.is11,Move.is01,Move.is10,Move.c5_j,Move.c5_jeq]}}
lemma Hi{i:Fin n}(f g:VH n->L)(h:∀m,f (D7 m)=g m) :
 (AN i (E3 tr)).countP f=(AN i tr).countP g:=by rw[Kd,E3,countP_map,countP_reverse];simp[comp_def,h]
lemma Ke(f:Dc tr):Dc (E3 tr):=λj k=>by
 have l:∀u v,J (E3 tr) j u v->J tr j (!v.1,!v.2) (!u.1,!u.2):=λ⟨a,b⟩ ⟨c,d⟩ ⟨_,i,h,e,g⟩=>by
  obtain⟨m,hm',rfl⟩:=mem_map.mp i;simp only[D7,A2,AX,D6,Bool.true_xor,Vn]at h e g
  exact⟨m,mem_reverse.mp hm',h,Vm (by simp[<-g.1]) (by simp[<-g.2]),Vm (by simp[<-e.1]) (by simp[<-e.2])⟩
 have:=f j;simp only[AO,Ak,Ai,AU,A3,Af,Bool.exists_bool]at k this;grind
lemma Js(h:An P s0 t tr)(f:Dc tr){i:Fin n}{b:L}(j:FD tr i b):FD (E3 tr) i b:=by{obtain⟨m,g,a,e⟩:=j;have c:=GQ h f (BB.mp g).1 (Dp a);exact⟨D7 m,by rw[Kd];exact mem_map_of_mem (mem_reverse.mpr g),(Gk m).2.2.1.trans a,by rw[(Gk m).1,c,e,UY]⟩}
lemma GR{s u:Uh n}{a:Ci n}{m:VH n}(h:H P s (a++[m]) u):u.1=m.s2/\u.2 m.tid=m.l2:=by{obtain⟨_,_,_,_,_,b⟩:=Ax.mp h;rw[<-b];simp[Ag]}
lemma Kt{α : Type*}{p:α->L}{l:Ud α}(h:∃m∈l,p m=Q):∃a m b,l=a++m::b/\p m=Q/\∀x∈a,p x=K:=by{induction l with| nil=>{obtain⟨_,c,_⟩:=h;cases c} | cons x j i=>{cases f:p x;{obtain⟨a,m,b,rfl,c,o⟩:=i (by obtain⟨m,c,g⟩:=h;exact(mem_cons.mp c).elim (λe=>by simp[e,f]at g) λh'=>⟨m,h',g⟩);exact⟨x::a,m,b,rfl,c,λy k=>(mem_cons.mp k).elim (λe=>e▸f) (o y)⟩};{exact⟨[],x,j,rfl,f,by simp⟩}}}
lemma LL{α : Type*}{p:α->L}{l:Ud α}(h:2<=l.countP p):∃a b c m1 m2,l=a++m1::(b++m2::c)/\p m1=Q/\p m2=Q:=by{obtain⟨a,m1,r,rfl,e,f⟩:=Kt (countP_pos_iff.mp (by omega:0<l.countP p));obtain⟨b,m2,c,rfl,i,_⟩:=Kt (countP_pos_iff.mp (by rw[countP_append,countP_cons,countP_eq_zero.mpr λx g=>by simp[f x g],e]at h;simp only[↓reduceIte,Nat.zero_add]at h;omega:0<r.countP p));exact⟨a,b,c,m1,m2,rfl,e,i⟩}
lemma Fh(w:An P s0 t tr)(f:Dc tr){i:Fin n}{b:L}(A:FD tr i b){m:VH n}(G:m∈AN i tr)(k:m.is01=K):m.l1=b/\m.l2=!b:=by{obtain⟨g,q,a,c⟩:=A;obtain⟨o,r⟩:=BB.mp q;obtain⟨j,s⟩:=BB.mp G;have l:=GQ w f o (Dp a);have e:=GQ w f j k;by_cases v:m.l1=b;{exact⟨v,by rw[e,v]⟩};{(have z:m.l1=!b:=by{cases b<;>cases h:m.l1<;>simp_all});exact(LK (f i) ⟨g,o,r,by rw[c],by rw[l,c]⟩ ⟨m,j,s,by rw[z],by rw[e,z,UY]⟩ (Dp a) k (Uf (by obtain⟨x,y⟩:=DE a;simp[x,y]))).elim}}
lemma Lj{i:Fin n}{b:L}{q:Ci n}(c:AP P i (!b) q b)(a:∀m∈q,m.is01=K->m.l1=b/\m.l2=!b):∃A B f,q=A++f::B/\f.is01=Q/\AP P i (!b) A (!b)/\AP P i b B b/\∀m∈B,m.is01=Q:=by{induction q using reverseRecOn with| nil=>{cases b<;>simp[AP]at c} | append_singleton q x ih=>{obtain⟨_,r,s,e,y,g⟩:=Bq.mp c;simp only[AP]at g;(have j:x.is01=Q:=US λh=>by{have:=(a x (by simp) h).2;cases b<;>simp_all});by_cases o:x.l1=b;{obtain⟨A,B,f,rfl,z,w,v,k⟩:=ih ((e.symm.trans o)▸r) (λm l=>a m (by simp[l]));exact⟨A,B++[x],f,by simp[append_assoc],z,w,CT v ⟨s,o,y,g⟩,λm l=>(mem_append.mp l).elim (k m) (by rintro h;simp_all)⟩};{(have h1':x.l1=!b:=by{cases b<;>cases h:x.l1<;>simp_all});exact⟨q,[],x,rfl,j,(e.symm.trans h1')▸r,rfl,by simp⟩}}}
lemma EK(hs:An P s0 t tr)(k:Dc tr){i:Fin n}{b:L}(hc:FD tr i b)
 {p1 p2 p3:Ci n} {m1 m2:VH n} (x:AN i tr=p1++m1::(p2++m2::p3))
 (s:m1.is01=false) (av:m2.s2=false) (aI:m1.is10=true\/m2.is10=true)
 (aQ:m1.s1=true\/p1≠[]):False:=by
 have Y:m2.is01=false:=by simp[Move.is01,av]
 have⟨q,c,g,G,an,aL⟩ :
  ∃q c g,tr=q++(c++[m2])++g/\AN i c=m1::p2 /\
   ∀u,H P s0 q u->H P u ((c++[m2])++g) t->u.1=true:=by
  obtain aK|aO:=aQ
  . obtain⟨q,aT,z,_,hr⟩:=Dd x;obtain⟨c,g,h2,af,_⟩:=Dd hr
    have aa:=(BB.mp (by rw[x];simp:m1∈AN i tr)).2
    exact⟨q,m1::c,g,by rw[z,h2];simp[append_assoc],by simpa[AN,aa]using af,λ_ _ hm=>hm.1.trans aK⟩
  . obtain⟨p1',S,rfl⟩:∃p1' S,p1=p1'++[S]:=by
     cases hr:p1.reverse with|nil=>exact Vx (reverse_eq_nil_iff.mp hr) aO | cons S r=>exact⟨r.reverse,S,by simpa using Vw reverse hr⟩
    have hq':AN i tr=p1'++S::((m1::p2)++m2::p3):=by rw[x];simp[append_assoc]
    have am:S.is01=true:=US λh=>by have:=Hh hs k i p1' S m1 (p2++m2::p3) (by simpa[append_assoc]using hq') h;simp[s]at this
    obtain⟨ao,aE,z,_,hr⟩:=Dd hq';obtain⟨c,g,h2,af,_⟩:=Dd hr
    exact⟨ao++[S],c,g,by rw[z,h2];simp[append_assoc],af,λ_ hp _=>(GR hp).1.trans (by simp[Move.is01]at am;exact am.2)⟩
 let aw:=c++[m2]
 have e:AN i aw=m1::(p2++[m2]):=by rw[CE,an];simp[AN,(BB.mp (by rw[x];simp:m2∈AN i tr)).2]
 obtain⟨v,aG,w⟩:=Ax.mp (G▸hs.1);obtain⟨u,U,j⟩:=Ax.mp aG
 have o:∀m∈AN i aw,m∈AN i tr:=λm hm=>by rw[G,CE,CE];exact mem_append_left _ (mem_append_right _ hm)
 have O:=Fh hs k hc (o m1 (by rw[e];simp)) s;have y:=Fh hs k hc (o m2 (by rw[e];simp)) Y
 have ah:=AM j i;rw[e]at ah
 obtain⟨aa,X,al,z⟩:=ah;obtain⟨_,aC,aP,ab,ap,ai⟩:=Bq.mp z
 simp only[AP]at ai
 rcases Lj (by rw[<-O.2,<-y.1,ab];exact aC) (λm hm=>Fh hs k hc (o m (by rw[e];simp[hm])))
  with⟨A,B,f,ac,R,aq,ar,aB⟩
 have V:D5 (m1::(A++f::B++[m2])):=by
  have h:=Hh hs k i;rw[G,CE,CE,e,ac]at h;exact Ka (IB (by simpa[append_assoc]using h))
 have ax:=IB (IA (by simpa[append_assoc]using V))
 have aJ:∀a as,A=a::as->a.is01=true:=λa as hA=>V [] m1 a (as++f::B++[m2]) (by simp[hA,append_assoc]) s
 have⟨l,aN,aj,ak,aH,aA,az⟩:∃l:VH n,l.tid=i/\l.l1=b/\l.l2=!b/\P i (l.s1,l.l1) (l.s2,l.l2) /\
  l.is01=false/\(l.is10.toNat:ℤ)+1=(m1.is10.toNat:ℤ)+(m2.is10.toNat:ℤ):=by
  obtain z|h2:=aI
  . exact⟨m2,aP,y.1,y.2,ap,Y,by simp[z];omega⟩
  . exact⟨m1,aa,O.1,O.2,al,s,by simp[h2]⟩
 exact Kb G hs k U j w (aL u U (Aj j w)) ((GR j).1.trans av) (B++l::A)
  (by rw[<-X,O.1,<-ai,y.2];exact CT ar ⟨aN,aj,aH,ak.symm▸aq⟩)
  (Ks aB λa x1 x2 b hq aF=>by cases a with|nil=>exact aJ x2 b (cons.inj hq).2 | cons _ as=>exact ax as x1 x2 b (cons.inj hq).2 aF)
  (by
   rw[e,ac];simp only[countP_append,countP_cons,countP_nil,R,F4 R,s,Y,aA,UV,↓reduceIte]
   cases aM:l.is10<;>cases z:m1.is10<;>cases h2:m2.is10<;>simp only[aM,z,h2,toNat_true,toNat_false,↓reduceIte,UV]at az ⊢<;>omega)
  (by rw[e,ac];simp;omega)
lemma Jt(s:An P s0 t tr)(f:Dc tr){i:Fin n}{b:L}(o:FD tr i b):(AN i tr).countP (·.is00)<=1:=by{by_contra hgt;obtain⟨p1,p2,p3,r,k,j,_,e⟩:=LL (by omega:2<=(AN i tr).countP (·.is00));have⟨g,l,a,_⟩:=o;have c:AN i tr=(p1++r::p2)++k::p3:=by{rw[j];simp[append_assoc]};rcases mem_append.mp (c▸l)with h|h;{obtain⟨x,v,w⟩:=append_of_mem h;rw[w]at c;exact EK s f o (p1:=x) (p2:=v) (p3:=p3) (m1:=g) (m2:=k) (by rw[c];simp[append_assoc]) (Dp a) (by simp[Move.is00]at e;exact e.2) (Uf a) (Uf (DE a).1)};{obtain rfl|y:=mem_cons.mp h;{simp_all [Move.is00,Move.is10]};{obtain⟨m,q,rfl⟩:=append_of_mem y;exact EK s f o (p1:=p1++r::p2) (p2:=m) (p3:=q) (m1:=k) (m2:=g) (by rw[j];simp[append_assoc]) (by cases k;simp_all [Move.is00,Move.is01]) (DE a).2 (Ae a) (Ae (by simp))}}}
def D8(tr:Ci n)(i:Fin n):ℤ := 3-((AN i tr).length:ℤ)+2*((AN i tr).countP (·.is01):ℤ)-2*((AN i tr).countP (·.is10):ℤ)
lemma LY{i:Fin n}{b h l1:L}{q:Ci n}(f:AP P i h q l1)(e:∀m∈q,m.is01=false->m.l1=b/\m.l2=!b):2*(q.countP (·.is01):ℤ)-(q.length:ℤ)=((xor b h).toNat:ℤ)-((xor b l1).toNat:ℤ)+2*(q.countP (·.c5_j b):ℤ)+(q.countP (·.c5_jeq):ℤ)/\q.length=q.countP (·.is00)+q.countP (·.is11)+q.countP (·.is10)+q.countP (·.is01):=by{induction q generalizing h with| nil=>{subst f;simp} | cons m w j=>{obtain⟨_,g,_,k⟩:=f;have v:=e m mem_cons_self;have⟨o,r⟩:=j k λx l=>e x (mem_cons_of_mem m l);simp only[countP_cons,length_cons];rw[<-g];clear j k e g;cases m with| mk _ a s c d=>{cases b<;>cases a<;>cases s<;>cases c<;>cases d<;>simp_all [Move.is00,Move.is11,Move.is10,Move.is01,Move.c5_j,Move.c5_jeq]<;>omega}}}
lemma KR(c:An P s0 t tr)(a:Dc tr){i:Fin n}(s:s0.2 i=false):let q:=AN i tr;0<=D8 tr i/\(D8 tr i<=1->∃m∈q,m.is10=true)/\(D8 tr i=1->(q.countP (·.is01):ℤ)-(q.countP (·.is10):ℤ)<=2)/\(D8 tr i=0->FD tr i false/\t.2 i=true/\q.countP (·.c5_j false)=0/\q.countP (·.c5_jeq)=0/\q.countP (·.is00)<=1/\q.countP (·.is11)<=1/\(q.countP (·.is01):ℤ)-(q.countP (·.is10):ℤ)=(q.countP (·.is00):ℤ)+(q.countP (·.is11):ℤ)-1):=by{by_cases b:∃m∈AN i tr,m.is10=true;({obtain⟨m,l,f⟩:=b;have g:FD tr i m.l1:=⟨m,l,f,rfl⟩;have A:(AN i tr).countP (·.is10)=1:=by{have:0<(AN i tr).countP (·.is10):=countP_pos_iff.mpr ⟨m,l,f⟩;by_contra hne;obtain⟨_,_,_,m1,m2,e,w,V⟩:=LL (by omega:2<=(AN i tr).countP (·.is10));exact EK c a g e (Dp w) (DE V).2 (Uf w) (Uf (DE w).1)};have⟨j,G⟩:=LY (AM c.1 i) λx S=>Fh c a g S;have z:=Jt c a g;have y:(AN i tr).countP (·.is11)<=1:=by{have:=Jt (Kc c) (Ke a) (Js c a g);rwa[Hi (·.is00) (·.is11) λx=>(Gk x).2.1]at this};rw[s]at j;unfold D8 at *;(have v:(-1:ℤ)<=((xor m.l1 false).toNat:ℤ)-((xor m.l1 (t.2 i)).toNat:ℤ):=by{cases m.l1<;>cases t.2 i<;>decide});refine⟨by omega,λ_=>⟨m,l,f⟩,λ_=>by omega,λU=>?_⟩;(cases R:m.l1<;>cases O:t.2 i<;>simp only[R,O,Bool.false_xor,Bool.true_xor,UX,UW,toNat_false,toNat_true]at j g U ⊢<;>try omega);exact⟨g,trivial,by omega,by omega,z,y,by omega⟩});{push Not at b;have k:(AN i tr).countP (·.is10)=0:=countP_eq_zero.mpr λm l=>by{simp[UT.mpr (b m l)]};have o:=(Jr (Hh c a i)).1;(have v:2<=D8 tr i:=by{unfold D8;rw[k];cases h:AN i tr with|nil=>simp | cons m _=>rw[h]at o;cases r:m.is01<;>simp[r]at o ⊢<;>omega});exact⟨by omega,λ_=>by omega,λ_=>by omega,λ_=>by omega⟩}}
lemma Kf(hs:An P s0 t tr)(X:Dc tr)(aw:s0.1=false)(ax:∃m∈tr,m.is10=true):∃u:Fin n,∀i≠u,FD tr i false->s0.2 i=false->(AN i tr).countP (·.c5_j false)=0->(AN i tr).countP (·.c5_jeq)=0->(AN i tr).countP (·.is00)=0:=by{obtain⟨g,gf,o,ac,ap,ak⟩:=Kt ax;obtain⟨u0,G,k⟩:=Ax.mp (ac▸hs.1);have hb:=CK G;have aA:g.countP (·.is10)=0:=countP_eq_zero.mpr λm hm=>by{simp[ak m hm]};have aC:∑i:Fin n,(AN i g).countP Move.is01=1:=by{rw[Cs];rw[aw,k.1.trans (DE ap).1,aA]at hb;simp at hb;omega};obtain⟨u,_,hu⟩:=Finset.exists_ne_zero_of_sum_ne_zero (by omega:∑i:Fin n,(AN i g).countP Move.is01≠0);refine⟨u,λi aE hc aJ ar aK=>?_⟩;have ab:∀m∈AN i g,m.is01=false:=λm hm=>UT.mpr (countP_eq_zero.mp (by{have:=Finset.single_le_sum (f:=λj=>(AN j g).countP Move.is01) (λ_ _=>Vk _) (Um.mpr ⟨aE,Uo i⟩);rw[<-UQ _ (λj=>(AN j g).countP Move.is01) (Uo u)]at aC;omega}) m hm);by_contra hne;obtain⟨e0,av,Y⟩:=countP_pos_iff.mp (Nat.pos_of_ne_zero hne);have⟨g0,ay,c,q⟩:=hc;obtain⟨a,b,w⟩:=append_of_mem ay;(have s:∀m∈AN i tr,m.is01=m.l1/\m.l2=!m.l1:=λm hm=>by{cases aI:m.is01;{obtain⟨x,y⟩:=Fh hs X hc hm aI;simp[x,y]};{have h1:=countP_eq_zero.mp ar m hm;have h2:=countP_eq_zero.mp aK m hm;cases x:m.l1<;>cases y:m.l2<;>simp_all [Move.c5_j,Move.c5_jeq]}});have ai:e0∈a:=by{rcases mem_append.mp (w▸av)with h|h;exact h;{obtain rfl|h:=mem_cons.mp h;{simp_all [Move.is00,Move.is10]};{obtain⟨b1,b2,rfl⟩:=append_of_mem h;exact(EK hs X hc (p1:=a) (p2:=b1) (p3:=b2) w (Dp c) (by simp[Move.is00]at Y;exact Y.2) (Uf c) (Uf (DE c).1)).elim}}};have V:=AM hs.1 i;rw[aJ,w]at V;obtain _|⟨e,_|⟨f,_|⟨x,r⟩⟩⟩:=a;{cases ai};{obtain⟨_,l,_,_,aD,_,_⟩:=V;have:=(s e (by rw[w];simp)).2;rw[l]at this;rw[aD,this]at q;cases q};{obtain⟨_,l,_,_,z,_,aB,_,_,_⟩:=V;have he:=s e (by rw[w];simp);have hf:=s f (by rw[w];simp);have hg:=s g0 (by rw[w];simp);have U:f.l1=true:=by{rw[z,he.2,l];rfl};have R:f.is01=true:=hf.1.trans U;have am:g0.l2=true:=by{rw[hg.2,q];rfl};have A:AN i g++AN i (gf::o)=e::f::g0::b:=by{rw[<-CE,<-ac,w];rfl};have⟨p,az,aF⟩:∃p:Ci n,D5 p/\AN i (gf::o)=(p++[f])++g0::b:=by{rcases hp:AN i g with _|⟨_,_|⟨y,_⟩⟩;{exact⟨[e],λ_ _ _ _ h=>by have:=Vw length h;simp at this;omega,by simpa[hp]using A⟩};{rw[hp]at A;exact⟨[],λ_ _ _ _ h=>by have:=Vw length h;simp at this,by simpa using(cons.inj A).2⟩};{rw[hp]at A;obtain⟨rfl,_⟩:=cons.inj (cons.inj A).2;exact Vx R (by simp[ab y (by rw[hp];simp)])}};obtain⟨aa,an,al,aq,_⟩:=Dd aF;have O:AN i (aa++[g0])=p++[f,g0]:=by{rw[CE,aq];simp[AN,aB,append_assoc]};obtain⟨v,S,ae⟩:=Ax.mp ((by rw[al];simp[append_assoc]:gf::o=(aa++[g0])++an)▸k);have aj:=AM S i;rw[O]at aj;obtain⟨_,aL,_,hfl1',_,_,_,_,ah⟩:=Bq.mp aj;simp only[AP]at ah;exact Kb (by rw[ac,al];simp[append_assoc]) hs X G S ae (k.1.trans (DE ap).1) ((GR S).1.trans (DE c).2) p (by rwa[hfl1'.symm.trans U,<-ah.symm.trans am]at aL) az (by rw[O];simp only[countP_append,countP_cons,countP_nil,R,F4 R,Dp c,c,UV,↓reduceIte];omega) (by rw[O];simp)};{obtain⟨_,l,_,_,z,_,_,ao,_,_⟩:=V;have he:=s e (by rw[w];simp);have hf:=s f (by rw[w];simp);have hx:=s x (by rw[w];simp);exact EK hs X hc (p1:=[e,f]) (p2:=r) (p3:=b) (by rw[w];rfl) (by rw[hx.1,ao,hf.2,z,he.2,l];rfl) (DE c).2 (Ae c) (Ae (by simp))}}
end Case1Int
open Finset in
lemma FE{n:ℕ}(hn:5<=n){P:Z n}{v t:Uh n}{b:VI n}(a:An P v t b)(g:v.2=D)(c:∀i:Fin n,¬AO (J b i) true):b.length<=3*n:=by{have y:∑i:Fin n,((AN i b).countP (·.is01):ℤ)=(b.countP (·.is01):ℤ):=by{exact_mod_cast Cs (·.is01) b};have e:∑i:Fin n,((AN i b).countP (·.is10):ℤ)=(b.countP (·.is10):ℤ):=by{exact_mod_cast Cs (·.is10) b};have hl:∑i:Fin n,((AN i b).length:ℤ)=(b.length:ℤ):=by{exact_mod_cast F3 b};have q:=CK a.1;have z:∑i:Fin n,D8 b i=3*(n:ℤ)-(b.length:ℤ)+2*((t.1.toNat:ℤ)-(v.1.toNat:ℤ)):=by{simp only[D8,sum_sub_distrib,sum_add_distrib,<-mul_sum,sum_const,card_univ,Vl,nsmul_eq_mul];rw[hl,y,e];omega};have l:=λi=>KR a c (i:=i) (by rw[g]);have ac:=sum_nonneg λi (_:i∈univ)=>(l i).1;by_cases O:v.1=false/\t.1=true;({obtain⟨o,k⟩:=O;by_cases ab:2<=∑i:Fin n,D8 b i;{rw[o,k]at z;simp at z;omega};{exfalso;have h1:∀i,D8 b i<=1:=λi=>by{have:=single_le_sum (f:=D8 b) (λj _=>(l j).1) (Uo i);omega};have s:∃m∈b,m.is10=true:=by{obtain⟨m,U,e⟩:=(l ⟨0,by omega⟩).2.1 (h1 _);exact⟨m,(BB.mp U).1,e⟩};obtain⟨u,hu⟩:=Kf a c o s;obtain⟨w,hw⟩:=Kf (Kc a) (Ke c) (by simp[A1,D6,k]) (by obtain⟨m,U,e⟩:=s;exact⟨D7 m,List.mem_map_of_mem (Ve.mpr U),(Gk m).2.2.1.trans e⟩);(have X:=sum_le_sum λi (_:i∈univ)=>show((AN i b).countP (·.is01):ℤ)-((AN i b).countP (·.is10):ℤ)<=(if i=u then(1:ℤ)else 0)+(if i=w then(1:ℤ)else 0)-1+3*D8 b i by{obtain⟨h0,_,aa,R⟩:=l i;have:=h1 i;by_cases S:D8 b i=0;{obtain⟨r,V,G,Y,x,A,aj⟩:=R S;have ak:((AN i b).countP (·.is00):ℤ)<=if i=u then 1 else 0 := if h:i=u then by{rw[Vu h];exact_mod_cast x} else by{rw[Vv h,hu i h r (by rw[g]) G Y];simp};have ah:((AN i b).countP (·.is11):ℤ)<=if i=w then 1 else 0:=if h:i=w then by rw[Vu h];exact_mod_cast A else by{have hz:=hw i h (Js a c r) (by simp[A1,D6,V]) (by rwa[Hi (·.c5_j false) (·.c5_j false) λm=>(Gk m).2.2.2.1]) (by rwa[Hi (·.c5_jeq) (·.c5_jeq) λm=>(Gk m).2.2.2.2]);rw[Hi (·.is00) (·.is11) λm=>(Gk m).2.1]at hz;rw[Vv h,hz];simp};omega};{have:=aa (by omega);split_ifs<;>omega}});simp only[sum_sub_distrib,sum_add_distrib,sum_ite_eq',Uo,↓reduceIte,sum_const,Us,Vl,nsmul_eq_mul,mul_one,<-mul_sum,y,e]at X;rw[o,k]at q;simp at q;omega}});{cases o:v.1<;>cases k:t.1<;>simp_all<;>omega}}
lemma H3{n:ℕ}(k:5<=n){P:Z n}{h t:Uh n}{e:VI n}(a:An P h t e)(b:h.2=D)(c:∀i:Fin n,¬AO (J e i) K):e.length<=3*n:=by{simpa using FE k (Ba a) b λi j=>c i (E0.mp (by{rwa[show J (e.map AH) i=λu v=>J e i (!u.1,u.2) (!v.1,v.2)by{funext ⟨_,_⟩ ⟨_,_⟩;apply propext;constructor;{rintro⟨_,g,f,l,o⟩;obtain⟨m,hm',rfl⟩:=Vb.mp g;exact⟨m,hm',f,by cases m;simp_all [AH],by cases m;simp_all [AH]⟩};{rintro⟨m,g,f,l,o⟩;exact⟨AH m,List.mem_map_of_mem g,f,by cases m;simp_all [AH]⟩}}]at j}))}
end Case1
section WorkerEngine
open Finset Function
def Ad{n:ℕ}(S:Ub n)(a b:Ua n):Ua n:=λj=>if j∈S then a j else b j
@[local simp] lemma LM{n:ℕ}(a b:Ua n) :
 Ad ∅ a b=b:=by funext j;simp[Ad]
@[local simp] lemma HO{n:ℕ}(x:Fin n)(S:Ub n)(a b:Ua n):Ad (insert x S) a b=update (Ad S a b) x (a x):=by{funext j;by_cases c:j=x<;>simp[Ad,update,c]}
lemma C6{n:ℕ}(S1 c:Ub n)(a b:Ua n):Ad (S1∪c) a b=Ad c a (Ad S1 a b):=by{funext j;by_cases f:j∈c<;>by_cases e:j∈S1<;>simp[Ad,e,f]}
@[local simp] lemma Ah{n:ℕ}{S:Ub n}{a b:Ua n}
 {j:Fin n} (c:j∉S):Ad S a b j=b j:=by simp[Ad,c]
@[local simp] lemma Bn{n:ℕ}{S:Ub n}{a b:Ua n}
 {j:Fin n} (c:j∈S):Ad S a b j=a j:=by simp[Ad,c]
lemma E1{n:ℕ}{P:Z n}{c e:L}
 {S:Ub n} {x:Fin n} (g:x∉S) (a b:Ua n)
 (f:P x (c,b x) (e,a x)) :
 H P (c,Ad S a b) [⟨x,c,b x,e,a x⟩]
  (e,Ad (insert x S) a b) :=
 ⟨rfl,Ah g,f,by rw[HO];rfl⟩
lemma BG{n:ℕ}{P:Z n}(s:L)(S:Ub n)(a b:Ua n)(f:∀i∈S,P i (s,b i) (s,a i)):∃c:VI n,c.length=S.card/\H P (s,b) c (s,Ad S a b):=by{classical induction S using Finset.induction_on with| empty=>{exact⟨[],rfl,by simp;rfl⟩} | @insert x S hx ih=>{obtain⟨c,h,e⟩:=ih (λi g=>f i (mem_insert_of_mem g));exact⟨c++[⟨x,s,b x,s,a x⟩],by simp[h,UD hx],Aj e (E1 hx a b (f x (mem_insert_self x S)))⟩}}
def PumpSpec.ready{n:ℕ}{P:Z n}{d:L}(p:VJ n P d)(l:Ua n):Prop :=
 match p.kind.activeBit with
 | some a=>l p.tid=a
 | none=>True
def PumpSpec.afterFires{n:ℕ}{P:Z n}{d:L}(p:VJ n P d)(k:ℕ)(l:Ua n):Ua n:=if p.kind.isAlt then update l p.tid (xor (decide (k % 2=1)) (l p.tid))else l
@[local simp] lemma PumpSpec.afterFires_zero{n:ℕ}{P:Z n}{d:L}(p:VJ n P d)(l:Ua n):p.afterFires 0 l=l:=by{funext j;unfold PumpSpec.afterFires;split_ifs<;>by_cases a:j=p.tid<;>simp[update,a]}
lemma PumpSpec.afterFires_ne{n:ℕ}{P:Z n}{d:L}(p:VJ n P d)(k:ℕ)(l:Ua n){j:Fin n}(a:j≠p.tid):p.afterFires k l j=l j:=by{unfold PumpSpec.afterFires;split_ifs<;>simp[update,a]}
lemma PumpSpec.afterFires_of_not_alt{n:ℕ}{P:Z n}{d:L}(p:VJ n P d)(h:p.kind.isAlt=K)(k:ℕ)(l:Ua n):p.afterFires k l=l:=by{simp[PumpSpec.afterFires,h]}
lemma PumpSpec.ready_of_eq{n:ℕ}{P:Z n}{d:L}(p:VJ n P d){b a:Ua n}(e:p.ready b)(c:a p.tid=b p.tid):p.ready a:=by{unfold PumpSpec.ready at *;cases h:p.kind.activeBit<;>simp_all}
lemma PumpSpec.afterFires_ready{n:ℕ}{P:Z n}{d:L}(p:VJ n P d)(k:ℕ){l:Ua n}(a:p.ready l):p.ready (p.afterFires k l):=by{unfold PumpSpec.ready PumpSpec.afterFires at *;cases b:p.kind<;>simp_all [PumpKind.activeBit,PumpKind.isAlt]}
lemma Ju{n:ℕ}{P:Z n}{d:L}(p:VJ n P d)
 {l:Ua n} (g:p.ready l) :
 ∃c:VI n,c.length=p.kind.cost /\
  H P (d,l) c (!d,p.afterFires 1 l):=by
 cases e:p.kind with
 | alt1 =>
  obtain⟨c,f,b⟩:=GP p e (s:=(d,l)) rfl
  exact⟨c,by simp[PumpKind.cost,f],by simpa[PumpSpec.afterFires,e,PumpKind.isAlt]using b⟩
 | pres1 a | pres2A a | pres2B a =>
  rcases ET p (a:=a) (by simp[e,PumpKind.activeBit]) (s:=(d,l)) rfl
   (by simpa[PumpSpec.ready,e,PumpKind.activeBit]using g)with⟨c,f,b⟩
  exact⟨c,by simpa[e]using f,by simpa[PumpSpec.afterFires,e,PumpKind.isAlt]using b⟩
section WInt
abbrev Lk(n:ℕ):=Ue (Fin n)
abbrev Jk(n:ℕ):=Fin n->L
variable {n : ℕ} {P : Z n}
lemma PumpSpec.c5_af_add{d:L}(p:VJ n P d)(b a:ℕ)(l:Jk n):p.afterFires (b+a) l=p.afterFires a (p.afterFires b l):=by{funext j;unfold PumpSpec.afterFires;split_ifs;({by_cases c:j=p.tid;({subst c;simp only[update_self];have:(b+a) % 2=(b % 2+a % 2) % 2:=Nat.add_mod _ _ _;cases e:decide (b % 2=1)<;>cases f:decide (a % 2=1)<;>cases l p.tid<;>simp_all<;>omega});{simp[update,c]}});rfl}
def Cj{d:L}(p:Ug (VJ n P d))(k:ℕ)(l:Jk n):Jk n :=
 match p with|none=>l | some q=>q.afterFires k l
def DV{d:L}(p:Ug (VJ n P d)):ℕ :=
 match p with|none=>0 | some q=>q.kind.cost
def Ck(O:Lk n)(a:Fin n->Uc)(d:Uc):ℕ := (O.filter (λi=>a i=d)).card
lemma Gl{O:Lk n}(a:Fin n->Uc){x:Fin n}(b:x∈O)(d:Uc):Ck (O.erase x) a d+(if a x=d then 1 else 0)=Ck O a d:=by{unfold Ck;rw[filter_erase];split_ifs with h;exact card_erase_add_one (Ul.mpr ⟨b,h⟩);{rw[erase_eq_of_notMem (by simp[h]),Nat.add_zero]}}
lemma Fi(p:∀d:L,Ug (VJ n P d))(t S1 A B:Lk n)(k:L->ℕ)(g sv:L)(c f:Jk n)(au:Disjoint t S1)(ay:Disjoint t A)(ao:Disjoint t B)(ar:Disjoint S1 A)(aA:Disjoint S1 B)(an:Disjoint A B)(aE:∀i∈t,P i (false,f i) (false,c i))(aC:∀i∈S1,P i (true,f i) (true,c i))(hA:∀i∈A,P i (false,f i) (true,c i))(hB:∀i∈B,P i (true,f i) (false,c i))(hn:∀d (q:VJ n P d),q∈p d->q.tid∉t∪S1∪A∪B)(hr:∀d (q:VJ n P d),q∈p d->q.ready f)(hc:∀(m:VJ n P false),m∈p false->∀(q1:VJ n P true),q1∈p true->m.tid=q1.tid->m.kind.isAlt=q1.kind.isAlt)(hp:∀d,p d=Uj->k d=0)(aq:A.card+k false+g.toNat=B.card+k true+sv.toNat)(G:(if g then 0<t.card else 0<S1.card)->1<=(if g then B.card else A.card)+k g):let O:=t∪S1∪A∪B;∃tr:VI n,tr.length=O.card+k false*DV (p false)+k true*DV (p true)/\H P (g,f) tr (sv,Cj (p true) (k true) (Cj (p false) (k false) (Ad O c f))):=by{(obtain⟨l,S,ae⟩:∃l:Fin n->Uc,(∀i∈t∪S1∪A∪B,P i ((l i).1,f i) ((l i).2,c i))/\Ck (t∪S1∪A∪B) l (false,false)=t.card/\Ck (t∪S1∪A∪B) l (true,true)=S1.card/\Ck (t∪S1∪A∪B) l (false,true)=A.card/\Ck (t∪S1∪A∪B) l (true,false)=B.card:=by{classical let l:Fin n->Uc:=λi => if i∈t then(false,false)else if i∈S1 then(true,true)else if i∈A then(false,true)else(true,false);have:=UB.mp au;have:=UB.mp ay;have:=UB.mp ao;have:=UB.mp ar;have:=UB.mp aA;have:=UB.mp an;(refine⟨l,λi hi=>by simp only[mem_union]at hi;dsimp only[l];split_ifs<;>first|exact aE i ‹_› | exact aC i ‹_› | exact hA i ‹_› | exact hB i (by tauto),?_,?_,?_,?_⟩);all_goals unfold Ck;congr 1;ext i;simp only[l,mem_filter,mem_union];split_ifs<;>simp_all});have v:Ck (t∪S1∪A∪B) l (false,true)+k false+g.toNat=Ck (t∪S1∪A∪B) l (true,false)+k true+sv.toNat:=by{omega};(have R:0<Ck (t∪S1∪A∪B) l (!g,!g)->1<=Ck (t∪S1∪A∪B) l (g,!g)+k g:=by{cases g<;>simp only[ae,UX,UW,↓reduceIte,UV]at G ⊢<;>exact G});dsimp only;generalize t∪S1∪A∪B=O at S hn v R ⊢;clear ae aq G au ay ao ar aA an aE aC hA hB t S1 A B;induction hM:O.card+k false+k true using Nat.strong_induction_on generalizing O k g f with| h M ih=>{have ai:(∃x∈O,∃b:L,l x=(g,b)/\(b=g\/Ck O l (g,g)=0))\/(Ck O l (g,g)=0/\Ck O l (g,!g)=0):=by{by_cases X:∃x∈O,l x=(g,g);{obtain⟨x,w,z⟩:=X;exact Uf ⟨x,w,g,z,Uf rfl⟩};{have av:Ck O l (g,g)=0:=Ut.mpr (filter_eq_empty_iff.mpr λy hy h=>X ⟨y,hy,h⟩);by_cases h2:∃x∈O,l x=(g,!g);{obtain⟨x,w,z⟩:=h2;exact Uf ⟨x,w,!g,z,Ae av⟩};{exact Ae ⟨av,Ut.mpr (filter_eq_empty_iff.mpr λy hy h=>h2 ⟨y,hy,h⟩)⟩}}};obtain⟨x,w,b,z,aK⟩|⟨V,Y⟩:=ai;({have aX:=card_erase_add_one w;have ax:=Gl l w (false,true);have am:=Gl l w (true,false);have aR:=Gl l w (g,g);have aM:=Gl l w (!g,!g);(obtain⟨tr,hl,U⟩:=ih ((O.erase x).card+k false+k true) (by omega) k b (update f x (c x)) (λd q hq=>q.ready_of_eq (hr d q hq) (Uv (show q.tid≠x from λe=>hn d q hq (e▸w)) _ _)) hp (O.erase x) (λi hi=>by rw[Uv (Um.mp hi).1];exact S i (UJ hi)) (λd q hq hm=>hn d q hq (UJ hm)) (by cases g<;>cases b<;>simp[z]at ax am v ⊢<;>omega) (by cases g<;>cases b<;>simp[z]at ax am aR aM aK R ⊢<;>omega) rfl);(rw[show Ad (O.erase x) c (update f x (c x))=Ad O c f by{funext j;by_cases hj:j=x<;>simp[Ad,update,hj,w]}]at U);exact⟨⟨x,g,f x,b,c x⟩::tr,by rw[Vc,hl];omega,rfl,rfl,by simpa[z]using S x w,U⟩});{by_cases as:0<k g;({cases o:p g with| none=>{exact Vx (hp g o) (by omega)} | some m=>{have ac:=hn g m o;obtain⟨tp,lp,aJ⟩:=Ju m (hr g m o);let k':=λd=>if d=g then k d-1 else k d;(obtain⟨tr,hl,U⟩:=ih (O.card+k' false+k' true) (by cases g<;>simp[k']<;>omega) k' (!g) (m.afterFires 1 f) (λd q hq=>by{(have al:∀{d1 d2}(p1:VJ n P d1)(r:VJ n P d2),(p1.tid=r.tid->p1.kind.isAlt=r.kind.isAlt)->r.ready f->r.ready (p1.afterFires 1 f):=λp1 r az ab=>by{unfold PumpSpec.ready at ab ⊢;unfold PumpSpec.afterFires;(cases aQ:r.kind<;>cases aP:p1.kind<;>simp only[aQ,aP,PumpKind.activeBit,PumpKind.isAlt,UV,↓reduceIte,update]at ab az ⊢);all_goals first|trivial|exact ab|(split_ifs with h;exact Vx h.symm (by simpa using az);exact ab)});(cases g<;>cases d);{cases o.symm.trans hq;exact m.afterFires_ready 1 (hr false m o)};{exact al m q (hc m o q hq) (hr true q hq)};exact al m q (λe=>(hc q hq m o e.symm).symm) (hr false q hq);{cases o.symm.trans hq;exact m.afterFires_ready 1 (hr true m o)}}) (λd hd=>if h:d=g then Vx (h▸hd) (by simp[o])else by simp[k',h,hp d hd]) O (λi hi=>by rw[m.afterFires_ne 1 _ λe=>ac (e▸hi)];exact S i hi) hn (by cases g<;>simp[k']at v as ⊢<;>omega) (by simp[V]) rfl);(rw[show Ad O c (m.afterFires 1 f)=m.afterFires 1 (Ad O c f)by{(funext j;by_cases hj:j=m.tid;{subst hj;unfold PumpSpec.afterFires;split_ifs<;>simp[Ad,ac]});{simp only[m.afterFires_ne _ _ hj,Ad]}}]at U);(have aw:Cj (p true) (k' true) (Cj (p false) (k' false) (m.afterFires 1 (Ad O c f)))=Cj (p true) (k true) (Cj (p false) (k false) (Ad O c f)):=by{cases g;{simp only[k',↓reduceIte,Bool.true_eq_false,o,Cj,<-m.c5_af_add,show 1+(k false-1)=k false by omega]};{simp only[k',↓reduceIte,UV,o];(have aL:Cj (p false) (k false) (m.afterFires 1 (Ad O c f))=m.afterFires 1 (Cj (p false) (k false) (Ad O c f)):=by{cases p false with|none=>rfl | some q1 =>{(funext j;simp only[Cj,PumpSpec.afterFires];split_ifs<;>try rfl);(by_cases X:j=q1.tid<;>by_cases h0:j=m.tid);{simp[update,X,h0.symm.trans X]};{simp[update,X,show q1.tid≠m.tid from λe=>h0 (X.trans e)]};{simp[update,h0,show m.tid≠q1.tid from λe=>X (h0.trans e)]};{simp[update,X,h0]}}});rw[aL];simp only[Cj,<-m.c5_af_add,show 1+(k true-1)=k true by omega]}});rw[aw]at U;have aS:m.kind.cost+(k g-1)*m.kind.cost=k g*m.kind.cost:=by{rw[VF,<-Nat.add_one_mul,Nat.sub_add_cancel as]};exact⟨tp++tr,by cases g<;>simp only[U9,lp,hl,k',↓reduceIte,Bool.true_eq_false,UV,o,DV]at aS ⊢<;>omega,Aj aJ U⟩}});{have ah:k g=0:=by{omega};have ad:Ck O l (!g,!g)=0:=by{omega};(have s:Ck O l (!g,g)=0/\k (!g)=0/\sv=g:=by{cases g<;>cases sv<;>simp at Y ah v ⊢<;>omega});(have S:O=∅:=eq_empty_of_forall_notMem λx w=>by{simp only[Ck,card_eq_zero,filter_eq_empty_iff]at V Y ad s;have X:=V w;have h2:=Y w;have h3:=ad w;have h4:=s.1 w;cases g<;>cases h:l x with| mk a b=>{cases a<;>cases b<;>simp only[h,UX,UW,not_true_eq_false]at X h2 h3 h4}});subst S;(have hk':k false=0/\k true=0:=by{cases g<;>[exact⟨ah,by simpa using s.2.1⟩;exact⟨by simpa using s.2.1,ah⟩]});exact⟨[],by simp[hk'.1,hk'.2],by rw[s.2.2,hk'.1,hk'.2];cases p false<;>cases p true<;>simp[Cj]<;>rfl⟩}}}}
end WInt
lemma FT{n:ℕ}{P:Z n}(A B:Ub n)(c:Disjoint A B)(e:A.card=B.card)(a b:Ua n)(h:∀i∈A,P i (K,b i) (Q,a i))(k:∀i∈B,P i (Q,b i) (K,a i)):∃f:VI n,f.length=A.card+B.card/\H P (K,b) f (K,Ad (A∪B) a b):=by{obtain⟨f,j,g⟩:=Fi (P:=P) (λ_=>Uj) ∅ ∅ A B (λ_=>0) K K a b (by simp) (by simp) (by simp) (by simp) (by simp) c (by simp) (by simp) h k (by simp) (by simp) (by simp) (by simp) (by simpa using e) (by simp);exact⟨f,by simpa[UE c]using j,by simpa[Cj]using g⟩}
lemma J0{n:ℕ}{P:Z n}(A B:Ub n)(c:Disjoint A B)(e:A.card=B.card)(a b:Ua n)(h:∀i∈A,P i (K,b i) (Q,a i))(k:∀i∈B,P i (Q,b i) (K,a i)):∃f:VI n,f.length=A.card+B.card/\H P (Q,b) f (Q,Ad (A∪B) a b):=by{obtain⟨f,j,g⟩:=Fi (P:=P) (λ_=>Uj) ∅ ∅ A B (λ_=>0) Q Q a b (by simp) (by simp) (by simp) (by simp) (by simp) c (by simp) (by simp) h k (by simp) (by simp) (by simp) (by simp) (by simpa using e) (by simp);exact⟨f,by simpa[UE c]using j,by simpa[Cj]using g⟩}
lemma DL{n:ℕ}{P:Z n}(h:VJ n P K)(c S1 A B:Ub n)(e f:L)(a b:Ua n)(q:Disjoint c S1)(r:Disjoint c A)(m:Disjoint c B)(l:Disjoint S1 A)(o:Disjoint S1 B)(j:Disjoint A B)(g:h.tid∉c∪S1∪A∪B)(R:A.card+1<=B.card)(y:h.ready b)(v:∀i∈c,P i (K,b i) (K,a i))(t:∀i∈S1,P i (Q,b i) (Q,a i))(S:∀i∈A,P i (K,b i) (Q,a i))(z:∀i∈B,P i (Q,b i) (K,a i)):let O:=c∪S1∪A∪B;let k:=B.card-A.card+f.toNat-e.toNat;∃s:VI n,s.length=O.card+h.kind.cost*k/\H P (e,b) s (f,h.afterFires k (Ad O a b)):=by{intro O k;have x:k=B.card-A.card+f.toNat-e.toNat:=rfl;(obtain⟨s,G,w⟩:=Fi (fun | false=>T h | true=>Uj) c S1 A B (fun | false=>k | true=>0) e f a b q r m l o j v t S z (fun | false=>by simpa using g | true=>by simp) (fun | false=>by simpa using y | true=>by simp) (by simp) (fun | false=>by simp | true=>by simp) (by rw[x];cases e<;>cases f<;>simp<;>omega) (λ_=>by cases e<;>cases f<;>simp only[x,↓reduceIte,UV,toNat_false,toNat_true]<;>omega));exact⟨s,by simpa[DV,O,Nat.mul_comm]using G,by simpa[Cj,O]using w⟩}
lemma B1{n:ℕ}{P:Z n}(g:VJ n P Q)(c S1 A B:Ub n)(e f:L)(a b:Ua n)(q:Disjoint c S1)(r:Disjoint c A)(m:Disjoint c B)(l:Disjoint S1 A)(o:Disjoint S1 B)(j:Disjoint A B)(h:g.tid∉c∪S1∪A∪B)(y:B.card+1<=A.card)(z:g.ready b)(v:∀i∈c,P i (K,b i) (K,a i))(t:∀i∈S1,P i (Q,b i) (Q,a i))(S:∀i∈A,P i (K,b i) (Q,a i))(G:∀i∈B,P i (Q,b i) (K,a i)):let O:=c∪S1∪A∪B;let k:=A.card-B.card+e.toNat-f.toNat;∃s:VI n,s.length=O.card+g.kind.cost*k/\H P (e,b) s (f,g.afterFires k (Ad O a b)):=by{intro O k;have x:k=A.card-B.card+e.toNat-f.toNat:=rfl;(obtain⟨s,R,w⟩:=Fi (fun | false=>Uj | true=>T g) c S1 A B (fun | false=>0 | true=>k) e f a b q r m l o j v t S G (fun | false=>by simp | true=>by simpa using h) (fun | false=>by simp | true=>by simpa using z) (by simp) (fun | false=>by simp | true=>by simp) (by rw[x];cases e<;>cases f<;>simp<;>omega) (λ_=>by cases e<;>cases f<;>simp only[x,↓reduceIte,UV,toNat_false,toNat_true]<;>omega));exact⟨s,by simpa[DV,O,Nat.mul_comm]using R,by simpa[Cj,O]using w⟩}
lemma Er{n:ℕ}{P:Z n}(l:VJ n P K)(k:VJ n P Q)(j S1 A B:Ub n)(f h:L)(a b:Ua n)(y:Disjoint j S1)(t:Disjoint j A)(w:Disjoint j B)(v:Disjoint S1 A)(x:Disjoint S1 B)(s:Disjoint A B)(m:l.tid∉j∪S1∪A∪B)(o:k.tid∉j∪S1∪A∪B)(r:A.card=B.card)(R:l.ready b)(G:k.ready b)(e:l.tid=k.tid->l.kind.isAlt=k.kind.isAlt)(U:∀i∈j,P i (K,b i) (K,a i))(S:∀i∈S1,P i (Q,b i) (Q,a i))(Y:∀i∈A,P i (K,b i) (Q,a i))(hB:∀i∈B,P i (Q,b i) (K,a i)):let O:=j∪S1∪A∪B;∃(g c:ℕ)(z:VI n),g<=1/\c<=1/\(g:ℤ)-(c:ℤ)=(h.toNat:ℤ)-(f.toNat:ℤ)/\z.length=O.card+g*l.kind.cost+c*k.kind.cost/\H P (f,b) z (h,k.afterFires c (l.afterFires g (Ad O a b))):=by{intro O;(let q:=if A.card=0 then 1 else 0;have aa:1<=A.card+q/\q<=1:=by{dsimp[q];split_ifs<;>omega});let g:=if f !=h then h.toNat else q;let c:=if f !=h then f.toNat else q;(obtain⟨z,X,V⟩:=Fi (fun | false=>T l | true=>T k) j S1 A B (fun | false=>g | true=>c) f h a b y t w v x s U S Y hB (fun | false=>by simpa using m | true=>by simpa using o) (fun | false=>by simpa using R | true=>by simpa using G) (by simpa using e) (fun | false=>by simp | true=>by simp) (by dsimp only[g,c];cases f<;>cases h<;>simp[r]) (λ_=>by dsimp only[g,c];cases f<;>cases h<;>simp only[<-r,bne_self_eq_false,Bool.false_bne,Bool.true_bne,UX,↓reduceIte,UV,toNat_true]<;>omega));exact⟨g,c,z,by dsimp only[g];cases f<;>cases h<;>simp<;>omega,by dsimp only[c];cases f<;>cases h<;>simp<;>omega,by dsimp only[g,c];cases f<;>cases h<;>simp,by simpa[DV,O]using X,by simpa[Cj,O]using V⟩}
lemma HP{n:ℕ}{P:Z n}(f:Ub n)(b a:Ua n)(e:∀i∈f,b i≠a i->∃g j,P i (g,b i) (j,a i)):∃c S1 A B:Ub n,Disjoint c S1/\Disjoint c A/\Disjoint c B/\Disjoint S1 A/\Disjoint S1 B/\Disjoint A B/\c∪S1∪A∪B=f.filter (λi=>decide (b i≠a i))/\(∀i∈c,P i (K,b i) (K,a i))/\(∀i∈S1,P i (Q,b i) (Q,a i))/\(∀i∈A,P i (K,b i) (Q,a i))/\(∀i∈B,P i (Q,b i) (K,a i)):=by{classical let O:=f.filter (λi=>decide (b i≠a i));let c:=O.filter (λi=>P i (K,b i) (K,a i));let S1:=(O \ c).filter (λi=>P i (Q,b i) (Q,a i));let A:=((O \ c) \ S1).filter (λi=>P i (K,b i) (Q,a i));let B:=((O \ c) \ S1) \ A;refine⟨c,S1,A,B,?_,?_,?_,?_,?_,disjoint_sdiff,?_,λ_ h=>(Ul.mp h).2,λ_ h=>(Ul.mp h).2,λ_ h=>(Ul.mp h).2,?_⟩;(any_goals simp only[c,S1,A,B,UB,mem_sdiff,mem_filter];tauto);{ext i;simp only[O,c,S1,A,B,mem_union,mem_sdiff,mem_filter];tauto};{intro i k;simp only[O,c,S1,A,B,mem_sdiff,mem_filter,VG]at k;obtain⟨g,j,l⟩:=e i k.1.1.1.1 k.1.1.1.2;cases g<;>cases j<;>tauto}}
end WorkerEngine
section Case2
open Finset Function
lemma AK{n:ℕ}{P:Z n}{i:Fin n}{a b:L}{q:VI n}(c:AP P i a q b)(e:a≠b):∃s1 s2,P i (s1,a) (s2,b):=by{induction q with| nil=>{exact Vx c e} | cons m o g=>{obtain⟨_,f,k,j⟩:=c;exact if h:m.l2=b then⟨m.s1,m.s2,by rwa[f,h]at k⟩else g ((by cases a<;>cases b<;>cases l:m.l2<;>simp_all:m.l2=a)▸j)}}
lemma AV{n:ℕ}{P:Z n}{u v:Uh n}{c:VI n}(a:H P u c v){i:Fin n}(b:u.2 i≠v.2 i):∃s1 s2,J c i (s1,u.2 i) (s2,v.2 i):=AK (AM (Ap a) i) b
lemma Au{n:ℕ}{a tr2:VI n}(b:∀m∈a,m∈tr2):∀i u v,J a i u v->J tr2 i u v:=λ_ _ _ ⟨m,e,c,f,g⟩=>⟨m,b m e,c,f,g⟩
lemma DW{n:ℕ}(f:VI n):J (f.reverse.map AX)=Aq (J f):=by{funext i u v;apply propext;refine⟨?_,λ⟨m,b,a,e,c⟩=>⟨AX m,Vb.mpr ⟨m,Ve.mpr b,rfl⟩,a,c,e⟩⟩;rintro⟨_,b,a,c,e⟩;obtain⟨m,hm',rfl⟩:=Vb.mp b;exact⟨m,Ve.mp hm',a,e,c⟩}
section
variable {n : ℕ} {P : Z n} {s0 t : Uh n} {tr : VI n}
abbrev Bg:=@Aj
lemma Cv{a b c d:Uh n}{e g f:VI n}(h:H P a e b)(i:H P b g c)(j:H P c f d):H P a (e++g++f) d:=Bg (Bg h i) j
lemma Hj{a:VI n}(h:An P s0 t tr)(b:H (J tr) s0 a t)(c:a.length<=3*n):tr.length<=3*n:=(h.2 _ (AT (Be h.1) b)).trans c
lemma F5{a:VI n}{b:L}(h:An P s0 t tr)(e:s0.1=b)(c:s0.2=D)(g:H (J tr) (b,D) a t)(f:a.length<=3*n):tr.length<=3*n :=
 Hj h (by rwa[show s0=(b,D) from Vm e c]) f
lemma Bi{a b:L}(h:a≠b):a=!b:=by cases a<;>cases b<;>simp_all
lemma BH{u v v':Uh n}{a:VI n}(h:H P u a v)(b:v.1=v'.1)(c:∀j,v.2 j=v'.2 j):H P u a v':=(Vm b (funext c))▸h
lemma A7{b e c a:L}{p:Fin n}(f:P p (b,c) (e,a)){l:Ua n}(g:l p=c):H P (b,l) [⟨p,b,c,e,a⟩] (e,update l p a):=⟨rfl,g,f,rfl⟩
lemma C7{d:L}{i:Fin n}(h:Af (P i) d)(l:Ua n):∃t:VI n,t.length=1/\H P (d,l) t (!d,update l i (!(l i))):=GP ⟨i,.alt1,h⟩ rfl (s:=(d,l)) rfl
lemma Gm{i:Fin n}{d a:L}(h:Ak (P i) d a){l:Ua n}(b:l i=a):∃t:VI n,t.length<=2/\H P (d,l) t (!d,l):=by{obtain h|h|h:=h;{exact⟨_,by simp,BH (A7 h b) rfl (by grind)⟩};{exact⟨_,by simp,BH (Bg (A7 h.1 b) (A7 h.2 (by simp))) rfl (by grind)⟩};{exact⟨_,by simp,BH (Bg (A7 h.1 b) (A7 h.2 (by simp))) rfl (by grind)⟩}}
lemma Fb{s:L}{c S1:Ub n}{b a:Ua n}(y:Disjoint c S1)(O:∀i∈c,P i (s,b i) (s,a i))(z:∀i∈S1,P i (!s,b i) (!s,a i)){q:Fin n}(m:q∉c)(x:q∉S1){v:L}{k:ℕ}(A:∀l,l q=b q->∃o:VI n,o.length<=k/\H P (s,l) o (!s,update l q v)):∃tr':VI n,tr'.length<=c.card+k+S1.card/\H P (s,b) tr' (!s,update (Ad (c∪S1) a b) q v):=by{obtain⟨S,G,r⟩:=BG s c a b O;obtain⟨o,U,g⟩:=A (Ad c a b) (Ah m);let e:=update (Ad c a b) q v;obtain⟨R,l1',f⟩:=BG (!s) S1 a e (λi w=>by rw[show e i=b i by dsimp only[e];rw[Uv (by rintro rfl;exact x w),Ah (UA.mp y w)]];exact z i w);have h:=Cv r g f;rw[show Ad S1 a e=update (Ad (c∪S1) a b) q v from funext λj=>by dsimp only[e];grind [Ad]]at h;exact⟨_,by simp only[U9,G,l1'];omega,h⟩}
lemma Kg{f:VH n->VH n}{g:Fin n->Uc->Uc}(j:∀m,(f m).tid=m.tid)(k:∀m,((f m).s1,(f m).l1)=g m.tid (m.s1,m.l1))(l:∀m,((f m).s2,(f m).l2)=g m.tid (m.s2,m.l2))(b:∀i x,g i (g i x)=x)(tr:VI n):J (tr.map f)=λi u v=>J tr i (g i u) (g i v):=by{funext i u v;apply propext;refine⟨λ⟨_,c,a,e,h⟩=>?_,λ⟨m,c,a,e,h⟩=>⟨f m,Vb.mpr ⟨m,c,rfl⟩,(j m).trans a,by rw[k,a,e,b],by rw[l,a,h,b]⟩⟩;obtain⟨m,hm',rfl⟩:=Vb.mp c;rw[j]at a;subst a;exact⟨m,hm',rfl,by rw[<-e,k,b],by rw[<-h,l,b]⟩}
lemma EL(tr:VI n):J (tr.map AH)=AG (J tr) :=
 Kg (f:=AH) (g:=λ_ x=>(!x.1,x.2)) (λ_=>rfl) (λ_=>rfl) (λ_=>rfl) (λ_ ⟨_,_⟩=>by simp) tr
lemma F6{j:Fin n}{a b c d:L}:J (tr.map AH) j (a,b) (c,d)↔J tr j (!a,b) (!c,d):=by rw[EL];simp[AG]
def Cw(t:Uh n)(tr:VI n):VI n:=(tr.reverse.map AX).map (A2 (Q,t.2))
lemma H4(t:Uh n)(tr:VI n):(Cw t tr).length=tr.length:=by simp[Cw]
lemma D9(t:Uh n)(tr:VI n):J (Cw t tr)=Az (Q,t.2) (Aq (J tr)):=by{rw[Cw,<-DW];exact Kg (f:=A2 (Q,t.2)) (g:=λi x=>(xor Q x.1,xor (t.2 i) x.2)) (λ_=>rfl) (λ_=>rfl) (λ_=>rfl) (λi ⟨a,b⟩=>by cases a<;>cases b<;>cases t.2 i<;>rfl) _}
lemma Hk(h:An P s0 t tr)(a:s0.2=D):An (Az (Q,t.2) (Aq P)) (!t.1,D) (!s0.1,t.2) (Cw t tr):=by{have h':=DD (Q,t.2) (ES h);rwa[show A1 (Q,t.2) t=(!t.1,D) from Vm (by simp[A1]) (funext λj=>by simp[A1]),show A1 (Q,t.2) s0=(!s0.1,t.2) from Vm (by simp[A1]) (funext λj=>by simp[A1,a])]at h'}
lemma DM{d:L}{j:Fin n}:Af (J (tr.map AH) j) (!d)↔Af (J tr j) d:=by rw[EL];cases d<;>simp[AG,Af]
lemma Jv{d a:L}{j:Fin n}:Ai (J (tr.map AH) j) (!d) a↔Ai (J tr j) d a:=by rw[EL];cases d<;>simp[AG,Ai]
lemma Jw{d a:L}{j:Fin n}:AU (J (tr.map AH) j) (!d) a↔AU (J tr j) d a:=by rw[EL];cases d<;>simp[AG,AU]
lemma Jx{d a:L}{j:Fin n}:A3 (J (tr.map AH) j) (!d) a↔A3 (J tr j) d a:=by rw[EL];cases d<;>simp[AG,A3]
lemma Fj{d a:L}{j:Fin n}:Ak (J (tr.map AH) j) (!d) a↔Ak (J tr j) d a:=by rw[EL];cases d<;>simp[AG,Ak,Ai,AU,A3]
lemma ID{d:L}{j:Fin n}:AO (J (tr.map AH) j) (!d)↔AO (J tr j) d:=by rw[EL];exact(E0 (E:=J tr j) (d:=!d)).trans (by cases d<;>rfl)
lemma Gn{d:L}{j:Fin n}:Af (J (Cw t tr) j) d↔Af (J tr j) d:=by rw[D9];cases d<;>cases h:t.2 j<;>simp[Af,Az,Aq,h]<;>tauto
lemma Ll{d a:L}{j:Fin n}:Ai (J (Cw t tr) j) d (xor (t.2 j) a)↔Ai (J tr j) d a:=by rw[D9];cases d<;>cases a<;>cases h:t.2 j<;>simp[Ai,Az,Aq,h]
lemma HQ{d a:L}{j:Fin n}:AU (J (Cw t tr) j) d (xor (t.2 j) a)↔A3 (J tr j) d a:=by rw[D9];cases d<;>cases a<;>cases h:t.2 j<;>simp[AU,A3,Az,Aq,h]<;>tauto
lemma Lm{d a:L}{j:Fin n}:A3 (J (Cw t tr) j) d (xor (t.2 j) a)↔AU (J tr j) d a:=by rw[D9];cases d<;>cases a<;>cases h:t.2 j<;>simp[AU,A3,Az,Aq,h]<;>tauto
structure c3a_WP {n : ℕ} (P : Z n) (W : Ue (Fin n)) (b t : Fin n → L) where
 S0:Ue (Fin n)
 S1:Ue (Fin n)
 A:Ue (Fin n)
 B:Ue (Fin n)
 d01:Disjoint S0 S1
 d0A:Disjoint S0 A
 d0B:Disjoint S0 B
 d1A:Disjoint S1 A
 d1B:Disjoint S1 B
 dAB:Disjoint A B
 hO:S0∪S1∪A∪B=W.filter (λi=>decide (b i≠t i))
 h0:∀i∈S0,P i (false,b i) (false,t i)
 h1:∀i∈S1,P i (true,b i) (true,t i)
 hA:∀i∈A,P i (false,b i) (true,t i)
 hB:∀i∈B,P i (true,b i) (false,t i)
section
variable {W : Ue (Fin n)} {b tgt : Fin n → L}
abbrev c3a_WP.O(w:c3a_WP P W b tgt):Ue (Fin n):=w.S0∪w.S1∪w.A∪w.B
lemma c3a_WP.hOf(w:c3a_WP P W b tgt):w.O=W.filter (λi=>decide (b i≠tgt i)):=w.hO
lemma c3a_WP.cS(w:c3a_WP P W b tgt):w.O.card=w.S0.card+w.S1.card+w.A.card+w.B.card:=by{obtain⟨_,_,_,_,a,c,g,h,f,e,_,_,_,_,_⟩:=w;rw[c3a_WP.O,UE (by grind [Finset.disjoint_left]),UE (by grind [Finset.disjoint_left]),UE a]}
lemma c3a_WP.cL{p:Fin n}(w:c3a_WP P (univ.erase p) b tgt):w.O.card<=n-1:=by{rw[w.hOf];exact(UF _ _).trans (le_of_eq (by rw[Uq (Uo p),Us,Vl]))}
lemma c3a_WP.tT(w:c3a_WP P W (D) tgt)(i:Fin n)(a:i∈w.O):tgt i=Q:=by{rw[w.hOf]at a;simp only[mem_filter,VG]at a;grind}
lemma c3a_WP.ov{p:Fin n}(w:c3a_WP P (univ.erase p) b tgt)(a:b p=tgt p):Ad w.O tgt b=tgt:=by{funext j;have:=VC.mp w.hO j;grind [Ad]}
lemma c3a_WP.part(W:Ub n)(b tgt:Ua n)(o:∀i∈W,b i≠tgt i->∃s1 s2,P i (s1,b i) (s2,tgt i)):Nonempty (c3a_WP P W b tgt):=by{obtain⟨l,S1,A,B,g,a,e,h,f,c,j,q,m,r,k⟩:=HP W b tgt o;exact⟨⟨l,S1,A,B,g,a,e,h,f,c,j,q,m,r,k⟩⟩}
def c3a_WP.cast{a:Z n}(h:P=a)(w:c3a_WP P W b tgt):c3a_WP a W b tgt:=⟨w.S0,w.S1,w.A,w.B,w.d01,w.d0A,w.d0B,w.d1A,w.d1B,w.dAB,w.hO,h▸w.h0,h▸w.h1,h▸w.hA,h▸w.hB⟩
def c3a_WP.swap(w:c3a_WP P W b tgt):c3a_WP (AG P) W b tgt where
 S0:=w.S1;S1:=w.S0;A:=w.B;B:=w.A
 d01:=w.d01.symm;d0A:=w.d1B;d0B:=w.d1A;d1A:=w.d0B;d1B:=w.d0A;dAB:=w.dAB.symm
 hO:=by ext j;have:=VC.mp w.hO j;grind
 h0 i h:=by simpa[AG]using w.h1 i h
 h1 i h:=by simpa[AG]using w.h0 i h
 hA i h:=by simpa[AG]using w.hB i h
 hB i h:=by simpa[AG]using w.hA i h
def c3a_WP.sw(w:c3a_WP (J tr) W b tgt):c3a_WP (J (tr.map AH)) W b tgt:=w.swap.cast (EL tr).symm
def c3a_WP.rx1(w:c3a_WP (J tr) W (D) t.2):c3a_WP (J (Cw t tr)) W (D) t.2 where
 S0:=w.S1;S1:=w.S0;A:=w.A;B:=w.B
 d01:=w.d01.symm;d0A:=w.d1A;d0B:=w.d1B;d1A:=w.d0A;d1B:=w.d0B;dAB:=w.dAB
 hO:=by ext j;have:=VC.mp w.hO j;grind
 h0 i h:=by have:=w.tT i (by grind);rw[D9];simpa[Az,Aq,this]using w.h1 i h
 h1 i h:=by have:=w.tT i (by grind);rw[D9];simpa[Az,Aq,this]using w.h0 i h
 hA i h:=by have:=w.tT i (by grind);rw[D9];simpa[Az,Aq,this]using w.hA i h
 hB i h:=by have:=w.tT i (by grind);rw[D9];simpa[Az,Aq,this]using w.hB i h
def c3a_SB(w:c3a_WP P W (D) tgt):Prop:=∀i∈w.B,¬P i Ab (K,tgt i)/\¬P i Ui (Q,tgt i)/\¬P i Ab (Q,tgt i)
lemma c3a_SB.rx1{w:c3a_WP (J tr) W (D) t.2}(h:c3a_SB w):c3a_SB (w.rx1 (t:=t)):=λi f=>by
 have e:=w.tT i (by simp[c3a_WP.rx1]at f;grind);have⟨a,b,c⟩:=h i f;rw[D9]
 exact⟨by simpa[Az,Aq,e]using b,by simpa[Az,Aq,e]using a,by simpa[Az,Aq,e]using c⟩
lemma c3a_SB.swA{w:c3a_WP (J tr) W (D) tgt}(e:∀i∈w.A,¬J tr i Ab (K,tgt i)/\¬J tr i Ui (Q,tgt i)/\¬J tr i Ui (K,tgt i)):c3a_SB w.sw:=λi f=>let⟨a,b,c⟩:=e i f;⟨λh=>b (F6.mp h),λh=>a (F6.mp h),λh=>c (F6.mp h)⟩
abbrev c3a_WP.run1(w:c3a_WP P W b tgt)(p0:VJ n P false)(su sv:L)(hn:p0.tid∉w.O)(hBA:w.A.card+1<=w.B.card)(hr:p0.ready b):=DL p0 w.S0 w.S1 w.A w.B su sv tgt b w.d01 w.d0A w.d0B w.d1A w.d1B w.dAB hn hBA hr w.h0 w.h1 w.hA w.hB
abbrev c3a_WP.run10(w:c3a_WP P W b tgt)(p1:VJ n P true)(su sv:L)(hn:p1.tid∉w.O)(hAB:w.B.card+1<=w.A.card)(hr:p1.ready b):=B1 p1 w.S0 w.S1 w.A w.B su sv tgt b w.d01 w.d0A w.d0B w.d1A w.d1B w.dAB hn hAB hr w.h0 w.h1 w.hA w.hB
lemma c3a_WP.ebwF(w:c3a_WP P W b tgt)(r:1<=w.A.card\/w.S1=∅)(g:w.A.card=w.B.card):∃tr':VI n,tr'.length<=w.O.card/\H P (K,b) tr' (K,Ad w.O tgt b):=by{classical have z:=w.cS;obtain⟨s,S1,A,B,Y,X,af,V,al,y,_,h0,h1,hA,hB⟩:=w;dsimp only[c3a_WP.O]at z r g ⊢;by_cases G:A.card=0;{have q:S1=∅:=r.elim (by omega) id;have f:=Ut.mp G;have o:B=∅:=Ut.mp (by omega);obtain⟨t0,l0,S⟩:=BG K s tgt b h0;exact⟨t0,by simp[l0,q,f,o],by simpa[q,f,o]using S⟩};{obtain⟨e,a⟩:=Uu.mp (by omega:0<A.card);obtain⟨U,c⟩:=Uu.mp (by omega:0<B.card);let A':=A.erase e;let B':=B.erase U;let x:=insert U (insert e (s∪S1));obtain⟨ak,aj,h⟩:=Fb Y h0 h1 (UA.mp X a) (UA.mp V a) (v:=tgt e) (k:=1) (λl hl=>⟨_,le_rfl,A7 (hA e a) hl⟩);have R:=BH (v':=(K,Ad x tgt b)) (A7 (hB U c) (l:=update (Ad (s∪S1) tgt b) e (tgt e)) (by rw[Uv (by grind [Finset.disjoint_left]),Ah (by grind [Finset.disjoint_left])])) rfl (λj=>by dsimp only[x];grind [Ad]);obtain⟨tp,lp,m⟩:=FT A' B' (y.mono (UO _ _) (UO _ _)) (by rw[Uq a,Uq c,g]) tgt (Ad x tgt b) (λi hi=>by rw[Ah (by grind [Finset.disjoint_left])];exact hA i (UJ hi)) (λi hi=>by rw[Ah (by grind [Finset.disjoint_left])];exact hB i (UJ hi));rw[<-C6,show x∪(A'∪B')=s∪S1∪A∪B by ext j;grind]at m;have:=Uq a;have:=Uq c;exact⟨_,by dsimp only[A',B']at lp;simp only[U9,Vc,Vd,lp];omega,Cv h R m⟩}}
lemma c3a_WP.ebw(w:c3a_WP P W b tgt)(s:L)(f:1<=w.A.card\/(s=K/\w.S1=∅)\/(s=Q/\w.S0=∅))(c:w.A.card=w.B.card):∃tr':VI n,tr'.length<=w.O.card/\H P (s,b) tr' (s,Ad w.O tgt b):=by{cases s;{exact w.ebwF (by grind) c};{have a:w.swap.O=w.O:=by{ext j;simp[c3a_WP.swap,c3a_WP.O];tauto};obtain⟨tr',g,e⟩:=w.swap.ebwF (by dsimp only[c3a_WP.swap];grind) c.symm;have ht':=BV e;rw[show AG (AG P)=P by funext i ⟨_,_⟩ ⟨_,_⟩;simp[AG],a]at ht';exact⟨tr'.map AH,by simpa[a]using g,by simpa[AL]using ht'⟩}}
lemma c3a_WP.ebwF1(w:c3a_WP P W b tgt)(s:L){p:Fin n}{v:L}{c:ℕ}(a:p∉w.O)(r:∀l,l p=b p->∃t:VI n,t.length<=c/\H P (s,l) t (!s,update l p v))(k:w.A.card=w.B.card):∃tr':VI n,tr'.length<=w.O.card+c/\H P (s,b) tr' (!s,update (Ad w.O tgt b) p v):=by{by_cases i:1<=w.A.card;{obtain⟨x,G,o⟩:=w.ebw s (.inl i) k;obtain⟨y,z,m⟩:=r _ (Ah a);exact⟨x++y,by simp only[U9];omega,Bg o m⟩};{have g:w.A=∅:=Ut.mp (by omega);have q:w.B=∅:=Ut.mp (by omega);have e:w.S0∪w.S1=w.O:=by{ext j;simp[c3a_WP.O,g,q]};have f:w.S1∪w.S0=w.O:=by{rw[union_comm,e]};cases s;{obtain⟨tr',lr',htr'⟩:=Fb (s:=K) w.d01 w.h0 w.h1 (λh=>a (by simp[h])) (λh=>a (by simp[h])) r;exact⟨tr',by rw[<-e,UE w.d01];omega,by rwa[e]at htr'⟩};{obtain⟨tr',lr',htr'⟩:=Fb (s:=Q) w.d01.symm w.h1 w.h0 (λh=>a (by simp[h])) (λh=>a (by simp[h])) r;exact⟨tr',by rw[<-f,UE w.d01.symm];omega,by rwa[f]at htr'⟩}}}
lemma c3a_WP.run2(w:c3a_WP P W b tgt)(f:VJ n P K)(a:VJ n P Q)(c e:L)(s:f.tid∉w.O)(j:a.tid∉w.O)(g:f.kind=.alt1)(x:a.ready b)(q:f.tid=a.tid->a.kind.isAlt=Q):∃r i tr',H P (c,b) tr' (e,a.afterFires i (f.afterFires r (Ad w.O tgt b)))/\(c.toNat+e.toNat+w.A.card+w.B.card+r+i) % 2=0/\(((tr'.length:ℤ)<=(1+(a.kind.cost:ℤ))*w.O.card+(a.kind.cost:ℤ)*((c.toNat:ℤ)-(e.toNat:ℤ))/\r=0)\/(tr'.length<=2*w.O.card+1/\i=0)\/tr'.length<=w.O.card+1+a.kind.cost):=by{have l:=w.cS;have m:f.kind.cost=1:=by{simp[g,PumpKind.cost]};have o:f.ready b:=by{simp[PumpSpec.ready,g,PumpKind.activeBit]};(have:c.toNat<=1:=by{cases c<;>simp});(have:e.toNat<=1:=by{cases e<;>simp});by_cases R:w.A.card+1<=w.B.card;{obtain⟨tr',v,k⟩:=w.run1 f c e s R o;exact⟨_,0,tr',by rw[PumpSpec.afterFires_zero];exact k,by omega,.inr (.inl ⟨by rw[v,m,l];omega,rfl⟩)⟩};{by_cases z:w.B.card+1<=w.A.card;{obtain⟨tr',v,k⟩:=w.run10 a c e j z x;refine⟨0,w.A.card-w.B.card+c.toNat-e.toNat,tr',by rw[PumpSpec.afterFires_zero];exact k,by omega,.inl ⟨?_,rfl⟩⟩;have y:((w.A.card-w.B.card+c.toNat-e.toNat:ℕ):ℤ)<=(w.O.card:ℤ)+(c.toNat:ℤ)-(e.toNat:ℤ):=by{omega};have:=mul_le_mul_of_nonneg_left y (Int.natCast_nonneg a.kind.cost);rw[v];push_cast;linarith};{obtain⟨r,i,tr',U,G,S,v,k⟩:=Er f a w.S0 w.S1 w.A w.B c e tgt b w.d01 w.d0A w.d0B w.d1A w.d1B w.dAB s j (by omega) o x (λh=>by rw[g];exact(q h).symm) w.h0 w.h1 w.hA w.hB;(have:i*a.kind.cost<=a.kind.cost:=by{obtain rfl|rfl:=Nat.le_one_iff_eq_zero_or_eq_one.mp G<;>simp});exact⟨r,i,tr',k,by omega,.inr (.inr (by rw[v,m,l];omega))⟩}}}
end
def Bj(s:Uh n):ℕ := (s.1.toNat+∑i:Fin n,(s.2 i).toNat) % 2
lemma Jy(l:Ua n)(x:Fin n)(v:L):∑i:Fin n,(update l x v i).toNat+(l x).toNat=(∑i:Fin n,(l i).toNat)+v.toNat:=by{have b:=add_sum_erase univ (λi=>(update l x v i).toNat) (Uo x);have e:=add_sum_erase univ (λi=>(l i).toNat) (Uo x);have c:∑i∈univ.erase x,(update l x v i).toNat=∑i∈univ.erase x,(l i).toNat:=sum_congr rfl λi a=>by{simp[(mem_erase.mp a).1]};rw[update_self]at b;omega}
lemma LZ{u v:Uh n}(a:H P u tr v)(b:∀m∈tr,m.l1≠m.l2):Bj v=(Bj u+tr.countP (·.isNonFlip)) % 2:=by{induction tr generalizing u with| nil=>{subst a;simp[Bj]} | cons m l f=>{obtain⟨c,e,_,g⟩:=a;rw[f g (λx h=>b x (U5 m h)),List.countP_cons];have i:=Jy u.2 m.tid m.l2;have:=b m U6;(have:Bj (Ag u m)=(Bj u+if m.isNonFlip then 1 else 0) % 2:=by{unfold Bj Ag Move.isNonFlip;rw[e]at i;rw[c];cases j:m.s1<;>cases k:m.s2<;>cases q:m.l1<;>cases o:m.l2<;>simp_all<;>omega});omega}}
lemma Kh(i g:Fin n)(G:Af (P i) K)(z:Af (P g) Q)(a:L)(t:Uh n)(w:c3a_WP P (univ \ ({i,g}:Ub n)) (D) t.2):∃(m:Ua n)(tr:VI n),H P (a,D) tr (t.1,m)/\tr.length<=2*w.O.card+2/\(∀j∉({i,g}:Ub n),m j=t.2 j)/\Bj (t.1,m)=(a.toNat+w.S0.card+w.S1.card) % 2:=by{classical let f:VJ n P K:=⟨i,.alt1,G⟩;let c:VJ n P Q:=⟨g,.alt1,z⟩;obtain⟨s,y,tr',q,v,b⟩:=w.run2 f c a t.1 (by simp[f,w.hOf]) (by simp[c,w.hOf]) rfl trivial (λ_=>rfl);have x:=w.cS;refine⟨_,tr',q,?_,λj R=>by rw[c.afterFires_ne _ _ (by grind),f.afterFires_ne _ _ (by grind)];have:=VC.mp w.hO j;grind [Ad],?_⟩;({simp only[c,PumpKind.cost]at b;obtain⟨h,_⟩|⟨h,_⟩|h:=b;({cases a<;>cases t.1<;>simp only[toNat_false,toNat_true]at h<;>omega});omega;omega});{simp only[Bj];have r:∑j:Fin n,(Ad w.O t.2 (D) j).toNat=w.O.card:=by{rw[sum_congr rfl λj _=>(if h:j∈w.O then by rw[Bn h,w.tT j h,Vu h];rfl else by rw[Ah h,Vv h];rfl:_=if j∈w.O then 1 else 0),sum_ite_mem,univ_inter,sum_const,smul_eq_mul,mul_one]};(have e:∀{d:L}(p:VJ n P d)(k:ℕ)(l:Ua n),p.kind=.alt1->(∑j:Fin n,(p.afterFires k l j).toNat) % 2=((∑j:Fin n,(l j).toNat)+k) % 2:=λp k l o=>by{rw[show p.afterFires k l=update l p.tid (xor (decide (k % 2=1)) (l p.tid))by simp[PumpSpec.afterFires,o,PumpKind.isAlt]];have:=Jy l p.tid (xor (decide (k % 2=1)) (l p.tid));by_cases S:k % 2=1<;>cases U:l p.tid<;>simp_all<;>omega});have:=e c y (f.afterFires s (Ad w.O t.2 (D))) rfl;have A:=e f s (Ad w.O t.2 (D)) rfl;rw[r]at A;omega}}
lemma HR(l i:Fin n)(z:Af (P l) K)(y:Af (P i) Q){e:Ua n}(x:∀j∉({l,i}:Ub n),e j=t.2 j)(R:Bj (t.1,e)=Bj t):∃tr':VI n,tr'.length<=2/\H P (t.1,e) tr' t:=by{classical have m:∀g:Ub n,(∀j∉g,e j=t.2 j)->(∑j∈g,(e j).toNat) % 2=(∑j∈g,(t.2 j).toNat) % 2:=λg S=>by{have:=sum_sdiff (UP g) (f:=λk=>(e k).toNat);have:=sum_sdiff (UP g) (f:=λk=>(t.2 k).toNat);have:∑k∈univ \ g,(e k).toNat=∑k∈univ \ g,(t.2 k).toNat:=sum_congr rfl λk X=>by{rw[S k (mem_sdiff.mp X).2]};simp only[Bj]at R;omega};by_cases V:e l=t.2 l;({(have G:e i=t.2 i:=by{have h:=m {i} (λj hj=>by grind);simp only[sum_singleton]at h;cases a:e i<;>cases b:t.2 i<;>simp_all});exact⟨[],Vk _,Vm rfl (funext λj=>by grind)⟩});{(have A:l≠i:=λh=>by{subst h;have h:=m {l} (by simpa using x);simp only[sum_singleton]at h;cases a:e l<;>cases b:t.2 l<;>simp_all});have Y:=m {l,i} x;rw[sum_pair A,sum_pair A]at Y;have O:(!e l)=t.2 l:=by{rw[Bi V,UY]};(have U:(!e i)=t.2 i:=by{cases a:e l<;>cases b:e i<;>cases c:t.2 l<;>cases d:t.2 i<;>simp_all});cases q:t.1;{obtain⟨s,v,o⟩:=C7 z e;obtain⟨r,w,ht1'⟩:=C7 y (update e l (!(e l)));exact⟨s++r,by simp[v,w],BH (Bg o ht1') q.symm (λj=>by grind)⟩};{obtain⟨r,w,ht1'⟩:=C7 y e;obtain⟨s,v,o⟩:=C7 z (update e i (!(e i)));exact⟨r++s,by simp[v,w],BH (Bg ht1' o) q.symm (λj=>by grind)⟩}}}
lemma Ev{E:(Uc)->(Uc)->Prop}(h:∀d a,¬Ak E d a){s s' a:L}(b:E (s,a) (s,!a))(c:E (s',!a) (!s',a)):False:=by{simp only[Ak,Ai,AU,A3,not_or,not_and,Bool.forall_bool,UX,UW]at h;cases s<;>cases s'<;>cases a<;>simp only[UX,UW]at b c<;>grind}
end
lemma GS{n:ℕ}(hn:5<=n){P:Z n}{s0 t:Uh n}{z:VI n}(l:An P s0 t z)(Y:s0=(false,D))(g:∀i:Fin n,∀d a:L,¬Ak (J z i) d a){i0 i1:Fin n}(h0:Af (J z i0) false)(h1:Af (J z i1) true):z.length<=3*n:=by{classical let o:=J z;let aq:=univ \ ({i0,i1}:Ub n);let O:=aq.filter (λi=>decide (false≠t.2 i));have ae:∀m∈z,m.l1≠m.l2:=λm hm he=>if hs:m.s1=m.s2 then BP l hm (Vm hs he)else g m.tid m.s1 m.l1 (.inl ⟨m,hm,rfl,rfl,Vm (Bi (Vo hs)) he.symm⟩);have aj:∀i∈O,t.2 i=true:=λi hi=>by{simp only[O,mem_filter,VG]at hi;grind};(have ax:∀c:Fin n->Uc,(∀i∈O,o i ((c i).1,false) ((c i).2,true))->(O.filter (λi=>decide ((c i).1=(c i).2))).card % 2=Bj t->z.length<=3*n:=λc hc hp=>by{let f (p:Uc):=O.filter (λi=>decide (c i=p));have hd:∀{p q},p≠q->Disjoint (f p) (f q):=λar=>UB.mpr λi h1 h2=>ar ((Vq (Ul.mp h1).2).symm.trans (Vq (Ul.mp h2).2));have ac:∀p i,i∈f p->o i (p.1,false) (p.2,t.2 i):=λp i hi=>by{have⟨ho,he⟩:=Ul.mp hi;rw[aj i ho];have:=hc i ho;rwa[(by simpa using he:c i=p)]at this};(let w:c3a_WP o aq (D) t.2:=⟨f Ab,f Aa,f Ac,f Ui,hd (by decide),hd (by decide),hd (by decide),hd (by decide),hd (by decide),hd (by decide),by ext j;simp only[f,O,mem_union,mem_filter,VG];obtain⟨a,b⟩:=c j;cases a<;>cases b<;>grind,ac Ab,ac Aa,ac Ac,ac Ui⟩);obtain⟨lv,t1,aZ,af,ho,a4⟩:=Kh i0 i1 h0 h1 false t w;(have aR:w.S0∪w.S1=O.filter (λi=>decide ((c i).1=(c i).2)):=by{ext j;simp only[w,f,mem_union,mem_filter,VG];obtain⟨a,b⟩:=c j;cases a<;>cases b<;>grind});obtain⟨t2,bb,aP⟩:=HR i0 i1 h0 h1 ho (a4.trans (by rw[toNat_false,zero_add,<-UE w.d01,aR];exact hp));have:w.O.card<=n-1:=by{rw[w.hOf];exact(UG (t:=univ.erase i0) λx hx=>by simp only[aq,mem_filter,mem_sdiff,mem_insert,mem_singleton,mem_erase,mem_univ]at hx ⊢;tauto).trans (by simp)};exact Hj l (Y.symm▸Bg aZ aP) (by simp only[U9];omega)});have ak:∀i∈O,∃s1 s2,o i (s1,false) (s2,true):=λi hi=>by{have aM:=aj i hi;simpa[Y,aM]using AV l.1 (i:=i) (by simp[Y,aM])};let A:Fin n->Uc:=λi=>if hi:i∈O then((ak i hi).choose,(ak i hi).choose_spec.choose)else Ab;have am:∀i∈O,o i ((A i).1,false) ((A i).2,true):=λi hi=>by{simp only[A,dif_pos hi];exact(ak i hi).choose_spec.choose_spec};let S:=O.filter (λi=>decide ((A i).1=(A i).2));by_cases ag:S.card % 2=Bj t;exact ax A am ag;{have aU:Bj t=(∑i:Fin n,(AN i z).countP (·.isNonFlip)) % 2:=by{have h1:=LZ l.1 ae;rw[Y,show Bj (n:=n) (false,D)=0 by simp[Bj],zero_add,<-Cs (·.isNonFlip) z]at h1;exact h1};obtain⟨k,V⟩:∃k:Fin n,(AN k z).countP (·.isNonFlip) % 2≠if k∈S then 1 else 0:=by{by_contra hall;push Not at hall;exact ag (aU.trans (by rw[Finset.sum_nat_mod,UR rfl λk _=>hall k];simp)).symm};(have aH:(AN k z).length % 2=(t.2 k).toNat:=by{(have ha:∀(a b:L)(q:VI n),AP P k a q b->(∀m∈q,m.l1≠m.l2)->(a.toNat+q.length) % 2=b.toNat:=λa b q hq aL=>by{induction q generalizing a with| nil=>{subst hq;cases a<;>simp} | cons m ms ih=>{obtain⟨_,af,_,hr⟩:=hq;have ao:=aL m U6;have a6:=ih m.l2 hr (λx hx=>aL x (U5 m hx));subst af;cases h1:m.l1<;>cases h2:m.l2<;>simp[h1,h2]at ao a6 ⊢<;>omega}});have X:=AM l.1 k;rw[Y]at X;simpa using ha false (t.2 k) (AN k z) X (λm hm=>ae m (BB.mp hm).1)});have aT:(AN k z).countP (·.isNonFlip) % 2≠(AN k z).length % 2->∃m∈AN k z,o k (m.s1,m.l1) (!m.s1,!m.l1):=λar=>by{obtain⟨m,hm,ap⟩:∃m∈AN k z,m.isNonFlip=false:=by{by_contra hno;push Not at hno;exact ar (Vw (· % 2) (List.countP_eq_length.mpr λm hm=>US (hno m hm)))};obtain⟨aE,aC⟩:=BB.mp hm;exact⟨m,hm,m,aE,aC,rfl,Vm (Bi (show m.s2≠m.s1 by intro h;simp[Move.isNonFlip,h]at ap)) (Bi (ae m aE).symm)⟩};have aP:Bj t<2:=Nat.mod_lt _ (by decide);have aG:∀e:Uc,k∈O->o k (e.1,false) (e.2,true)->((e.1=e.2)↔k∉S)->z.length<=3*n:=λe R he a7=>by{refine ax (update A k e) (λi hi=>by grind) ?_;by_cases hk:k∈S;{rw[show O.filter (λi=>decide ((update A k e i).1=(update A k e i).2))=S.erase k by ext j;grind,Uq hk];have:=Uu.mpr ⟨k,hk⟩;omega};{rw[show O.filter (λi=>decide ((update A k e i).1=(update A k e i).2))=insert k S by ext j;grind,UD hk];omega}};by_cases r:k∈S;{simp only[r,↓reduceIte]at V;have R:=(Ul.mp r).1;obtain⟨mf,_,U⟩:=aT (by rw[aH,aj k R];simpa using V);have ap:o k ((A k).1,false) ((A k).1,true):=by{have:=am k R;rwa[<-(by simpa using(Ul.mp r).2:(A k).1=(A k).2)]at this};have ao:mf.l1=false:=by{cases h:mf.l1 with|false=>rfl | true=>rw[h]at U;exact False.elim (Ev (g k) ap U)};rw[ao]at U;exact aG (mf.s1,!mf.s1) R U (by simp[r])};{simp only[r,↓reduceIte]at V;obtain⟨v,aS,aD⟩:∃m∈AN k z,m.isNonFlip=true:=by{by_contra hno;push Not at hno;have:(AN k z).countP (·.isNonFlip)=0:=List.countP_eq_zero.mpr hno;omega};obtain⟨ai,an⟩:=BB.mp aS;have ay:v.l2=!v.l1:=Bi (ae v ai).symm;have G:o k (v.s1,v.l1) (v.s1,!v.l1):=⟨v,ai,an,rfl,Vm (show v.s1=v.s2 by simpa[Move.isNonFlip]using aD).symm ay⟩;(have aF:∀{d},Af (o k) d->False:=λha=>by{cases hl:v.l1<;>rw[hl]at G;exact Ev (g k) G ha.2;exact Ev (g k) G ha.1});by_cases aJ:k=i0;exact False.elim (aF (aJ▸h0));{by_cases az:k=i1;exact False.elim (aF (az▸h1));{by_cases aI:t.2 k=true;{have R:k∈O:=Ul.mpr ⟨mem_sdiff.mpr ⟨Uo k,by simp[aJ,az]⟩,by simp[aI]⟩;have aN:o k ((A k).1,false) (!(A k).1,true):=by{have hne':(A k).1≠(A k).2:=λh=>r (Ul.mpr ⟨R,by simp[h]⟩);rw[<-Bi hne'.symm];exact am k R};have a3:v.l1=false:=by{cases hl:v.l1 with|false=>rfl | true=>rw[hl]at G;exact False.elim (Ev (g k) G (by simpa using aN))};rw[a3]at G;exact aG (v.s1,v.s1) R G (by simp[r])};{exfalso;have aK:t.2 k=false:=UT.mpr aI;obtain⟨mf,_,U⟩:=aT (by rw[aH,aK];simpa using V);by_cases aQ:mf.l1=v.l1;{have X:=AM (Ap l.1) k;rw[Y,aK]at X;obtain⟨q1,q2,aY⟩:=Va aS;rw[aY]at X;obtain⟨_,aB,_,af,_,aV⟩:=Bq.mp X;obtain⟨x,y,aA⟩:∃x y,o k (x,!v.l1) (y,v.l1):=by{cases hl:v.l1;{rw[ay,hl]at aV;exact AK aV (by decide)};{rw[<-af,hl]at aB;exact AK aB (by decide)}};by_cases ah:x=y;{exact Ev (g k) (s:=x) (s':=mf.s1) (a:=!v.l1) (by subst ah;rw[UY];exact aA) (by rw[UY,<-aQ];exact U)};{exact Ev (g k) G (by rwa[Bi (Vo ah)]at aA)}};{exact Ev (g k) G (by have h:=Bi aQ;rwa[h,UY]at U)}}}}}}}
section
variable {n : ℕ} {P : Z n} {s0 t : Uh n} {tr : VI n}
lemma Fk(hn:5<=n)(c:An P s0 t tr)(o:s0.2=D){k b:Fin n}(y:k≠b)(Y:Af (J tr k) K)(A:Af (J tr b) Q){a:L}(hp:Ak (J tr b) K a):tr.length<=3*n:=by{classical let v:=univ \ ({k,b}:Ub n);obtain⟨w⟩:=c3a_WP.part (P:=J tr) v (D) t.2 (λi _ h=>by have:=AV c.1 (i:=i) (by rwa[o]);rwa[o]at this);obtain⟨m,t1,S,ap,ho,_⟩:=Kh k b Y A s0.1 t w;have al:w.O.card<=n-2:=by{rw[w.hOf];exact(UF v _).trans (le_of_eq (by simp only[v,card_sdiff_of_subset (UP _),card_univ,Vl,card_pair y]))};by_cases aa:Bj (t.1,m)=Bj t;{obtain⟨V,q,e⟩:=HR k b Y A ho aa;exact F5 c rfl o (Bg S e) (by simp only[U9];omega)};{(have r:∀(s:L)(l:Ua n),Bj (!s,l)≠Bj (s,l):=λs l=>by{unfold Bj;cases s<;>simp<;>omega});(have g:∀(s:L)(l:Ua n)(x:Fin n),Bj (!s,update l x (!(l x)))=Bj (s,l):=λs l x=>by{unfold Bj;have:=Jy l x (!(l x));cases s<;>cases h:l x<;>simp_all<;>omega});have R:∀f:Ua n,∃le tr',tr'.length<=4/\H (J tr) (K,f) tr' (Q,le)/\(∀j∉({k,b}:Ub n),le j=f j)/\Bj (Q,le)≠Bj (K,f):=λf=>by{by_cases U:f b=a;{obtain⟨tq,lq,z⟩:=Gm hp U;exact⟨f,tq,by omega,z,λ_ _=>rfl,r K f⟩};{obtain⟨t0,l0,af⟩:=C7 Y f;obtain⟨t1',l1',ht1'⟩:=C7 A (update f k (!(f k)));let lx':=update (update f k (!(f k))) b (!(f b));rw[Uv y.symm]at ht1';obtain⟨tq,lq,z⟩:=Gm hp (l:=lx') (by simp only[lx',update_self];exact(Bi (Vo U)).symm);exact⟨lx',t0++t1'++tq,by simp only[U9,l0,l1'];omega,Cv af ht1' z,λj G=>by grind,by rw[show Bj (K,f)=Bj (K,lx')by rw[<-g K f k,UX,<-g Q _ b,Uv y.symm];rfl];exact r K lx'⟩}};obtain⟨lv',tp,ak,ae,ah,aq⟩:∃lv' tp,tp.length<=5/\H (J tr) (t.1,m) tp (t.1,lv')/\(∀j∉({k,b}:Ub n),lv' j=m j)/\Bj (t.1,lv')≠Bj (t.1,m):=by{cases t.1;{obtain⟨X,t1',hl1',ht1',av,au⟩:=R m;obtain⟨V,q,e⟩:=C7 A X;exact⟨_,t1'++V,by simp only[U9,q];omega,Bg ht1' e,λj G=>by grind,by rwa[show Bj (K,update X b (!(X b)))=Bj (Q,X) from g Q X b]⟩};{obtain⟨t1',hl1',ht1'⟩:=C7 A m;obtain⟨l2,V,q,e,ad,am⟩:=R (update m b (!(m b)));exact⟨l2,t1'++V,by simp only[U9,hl1'];omega,Bg ht1' e,λj G=>by rw[ad j G];grind,by rwa[<-show Bj (K,update m b (!(m b)))=Bj (Q,m) from g Q m b]⟩}};obtain⟨V,q,e⟩:=HR k b Y A (λj G=>(ah j G).trans (ho j G)) (by have h2:∀x:Uh n,Bj x<2:=λ_=>Nat.mod_lt _ (by decide);have:=h2 (t.1,m);have:=h2 (t.1,lv');have:=h2 t;omega);exact F5 c rfl o (Cv S ae e) (by simp only[U9];omega)}}
end
lemma Dv{n:ℕ}(k:5<=n){P:Z n}{o t:Uh n}{c:VI n}(b:An P o t c)(f:o=(K,D)){j i:Fin n}(g:j≠i)(m:Af (J c j) K)(l:Af (J c i) Q)(e:(∃a,Ak (J c i) K a)\/(∃a,Ak (J c j) Q a)):c.length<=3*n:=by{obtain⟨a,h⟩|⟨a,h⟩:=e;exact Fk k b (Vw Prod.snd f) g m l h;{have q:(c.map AH).length<=3*n:=Fk k (Ba b) (Vw Prod.snd f) g.symm (DM.mpr l) (DM.mpr m) (Fj.mpr h);simpa using q}}
lemma Es{n:ℕ}{f:VI n}{p:Fin n}{d a:L}(h:Ak (J f p) d a):∃m∈f,m.tid=p/\m.l1=a:=by{obtain⟨m,c,b,e,_⟩|⟨⟨m,c,b,e,_⟩,_⟩|⟨⟨m,c,b,e,_⟩,_⟩:=h<;>exact⟨m,c,b,Vw Prod.snd e⟩}
lemma Dq{n:ℕ}{P e:Z n}{i:Fin n}{a b:L}{q:VI n}(c:∀u v,P i u v->e i u v)(h:AP P i a q b):AP e i a q b:=by{induction q generalizing a with|nil=>exact h | cons _ _ f=>exact⟨h.1,h.2.1,c _ _ h.2.2.1,f h.2.2.2⟩}
lemma EU{n:ℕ}{P:Z n}{i:Fin n}{a b:L}{q:VI n}(h:AP P i a q b):AP (Aq P) i b (q.reverse.map AX) a:=by{induction q generalizing a with| nil=>{simpa[AP]using h.symm} | cons m k c=>{obtain⟨e,f,j,g⟩:=h;rw[List.reverse_cons,List.map_append];exact Bq.mpr ⟨m.l2,c g,e,rfl,j,f⟩}}
lemma Ea{n:ℕ}{P:Z n}{b t:Uh n}{k:VI n}(i:H P b k t)(h:b.1≠t.1):∃(c a:VI n)(m:VH n)(u:Uh n),k=c++m::a/\H P b c u/\u.1=b.1/\(∀x∈c,x.s1=b.1/\x.s2=b.1)/\m.s1=b.1/\m.s2=!b.1/\u.2 m.tid=m.l1/\P m.tid (m.s1,m.l1) (m.s2,m.l2)/\H P (Ag u m) a t:=by{induction k generalizing b with| nil=>{exact Vx (Vw Prod.fst i) h} | cons x A G=>{obtain⟨e,f,g,r⟩:=i;by_cases s:x.s2=b.1;{obtain⟨c,a,m,u,j,O,v,R,w,z,l,q,o⟩:=G r (by rw[show(Ag b x).1=b.1 from s];exact h);exact⟨x::c,a,m,u,by rw[j];rfl,⟨e,f,g,O⟩,by grind [Ag],λy S=>by grind [Ag],by grind [Ag],by grind [Ag],l,q,o⟩};{exact⟨[],A,x,b,rfl,rfl,rfl,by simp,e.symm,Bi s,f,g,r⟩}}}
lemma Fl{n:ℕ}{P:Z n}{e t:Uh n}{U:VI n}{p:Fin n}{a:L}(s:H P e U t)(g:e.2 p≠a)(w:t.2 p=a):∃(f b:VI n)(m:VH n)(u:Uh n),U=f++m::b/\H P e f u/\u.2 p=e.2 p/\(∀x∈f,x.tid=p->x.l1=e.2 p/\x.l2=e.2 p)/\m.tid=p/\m.s1=u.1/\m.l1=e.2 p/\m.l2=a/\P p (m.s1,m.l1) (m.s2,m.l2)/\H P (Ag u m) b t:=by{induction U generalizing e with| nil=>{subst s;exact Vx w g} | cons x xs ih=>{obtain⟨k,j,r,Y⟩:=s;by_cases z:x.tid=p/\x.l2=a;{obtain⟨rfl,O⟩:=z;exact⟨[],xs,x,e,rfl,rfl,rfl,by simp,rfl,k.symm,j.symm,O,r,Y⟩};{have c:(Ag e x).2 p=e.2 p:=by{simp only[Ag,update_apply];split_ifs with h;exact(Bi (λR=>z ⟨h.symm,R⟩)).trans (Bi g).symm;rfl};obtain⟨f,b,m,u,v,hp,A,q,S,V,l,o,X,G⟩:=ih Y (c.symm▸g);exact⟨x::f,b,m,u,by rw[v];rfl,⟨k,j,r,hp⟩,A.trans c,λy hy i=>(U7.mp hy).elim (λh=>by subst h;exact⟨i▸j.symm,(Bi (λR=>z ⟨i,R⟩)).trans (Bi g).symm⟩) (λhy'=>⟨(q y hy' i).1.trans c,(q y hy' i).2.trans c⟩),S,V,l.trans c,o,X,G⟩}}}
lemma De{n:ℕ}{P:Z n}{c u:Uh n}{b:VI n}{q:Fin n}(e:H P c b u)(a:∀x∈b,x.s1=c.1/\x.s2=c.1)(f:c.2 q≠u.2 q):J b q (c.1,c.2 q) (c.1,u.2 q):=by{obtain⟨_,_,m,g,h,j,k⟩:=AV e f;have⟨i,l⟩:=a m g;exact⟨m,g,h,Vm i (by simpa using Vw Prod.snd j),Vm l (by simpa using Vw Prod.snd k)⟩}
lemma CD{n:ℕ}{P:Z n}{d:L}(p:VJ n P d)(b:p.kind=.alt1)(k:ℕ)(a:Ua n):p.afterFires k a p.tid=if k % 2=1 then !(a p.tid)else a p.tid:=by{simp only[PumpSpec.afterFires,b,PumpKind.isAlt,↓reduceIte,update_self];by_cases c:k % 2=1<;>simp[c]}
section
variable {n : ℕ} {P : Z n} {s0 t : Uh n} {tr : VI n}
lemma H5{α : Type*}[DecidableEq α]{A B a c f b e:Ue α}(g:c=(A \ a)∪b)(h:f=(B \ a)∪e):c.card+(A∩a).card<=A.card+b.card/\B.card<=f.card+(B∩a).card:=by{have:=card_union_le (A \ a) b;have:=UC A a;have:=UG (UK (s₁ := B \ a) (s₂ := e));have:=UC B a;grind}
lemma F7{s a b:L}{p:Fin n}{l:Ua n}(c:l p=a)(e:a≠b->P p (s,a) (s,b)) :
 ∃tr':VI n,tr'.length<=1/\H P (s,l) tr' (s,update l p b) :=
 if h:a=b then⟨[],by simp,Vm rfl (by rw[<-h,<-c,update_eq_self])⟩else⟨[⟨p,s,a,s,b⟩],by simp,A7 (e h) c⟩
lemma KS(S:H P s0 tr t){i:Fin n}{u v:Uc}(X:J tr i u v)(o:s0.1≠u.1):∃(q:Fin n)(l1 l2:L),J tr q (s0.1,l1) (!s0.1,l2)/\(l1≠s0.2 q->J tr q (s0.1,s0.2 q) (s0.1,l1))/\(∃ch,AP (J tr) q l2 ch (t.2 q)):=by{obtain⟨m0,U,_,z,_⟩:=X;obtain⟨V,O,f⟩:=Va U;obtain⟨u0,w,b⟩:=Ax.mp (f▸S);have k:u0.1=u.1:=by{obtain⟨s,_,_,_⟩:=b;rw[s];exact Vw Prod.fst z};obtain⟨p1,p2,a,u1,c,R,_,j,r,G,m,_,y⟩:=Ea w (k▸o);have e:∀x∈V,x∈tr:=λx l=>by{rw[f];simp[l]};refine⟨a.tid,a.l1,a.l2,⟨a,e a (by rw[c];simp),rfl,Vm r rfl,Vm G rfl⟩,λA=>by{have g:=De R j (by rw[m];exact A.symm);rw[m]at g;exact Au (λx l=>e x (by rw[c];simp[l])) a.tid _ _ g},?_⟩;have Y:=AT (Au (tr2:=tr) λx l=>(U8.mp l).elim (λh=>e x (by rw[c];simp[h])) (λh=>by rw[f];exact VB V h)) (Ap (Bg y b));exact⟨AN a.tid (p2++m0::O),by simpa[Ag]using AM Y a.tid⟩}
lemma ME(h:H P s0 tr t){i:Fin n}{u v:Uc}(k:J tr i u v)(e:t.1≠v.1):∃(q:Fin n)(f g:L),J tr q (!t.1,g) (t.1,f)/\(f≠t.2 q->J tr q (t.1,f) (t.1,t.2 q))/\(∃j,AP (J tr) q (s0.2 q) j g):=by{obtain⟨q,f,g,b,c,j,a⟩:=KS (Bk h) (by rw[DW];exact k) e;rw[DW]at b c a;exact⟨q,f,g,b,c,j.reverse.map AX,EU a⟩}
structure c3a_R1 {n : ℕ} (P : Z n) (s0 : Uh n) (p : Fin n) (a : L) where
 s:L
 l:Fin n->L
 t:VI n
 q:Ug (Fin n)
 vt:H P s0 t (s,l)
 lp:l p=a
 le:t.length<=3
 nq:∀j≠p,T j≠q->l j=s0.2 j
 z:s0.2 p=a->t=[]/\s=s0.1/\l=s0.2/\q=Uj
 hq:∀x,q=T x->x≠p/\l x=!s0.2 x/\(P x (s0.1,s0.2 x) (!s0.1,!s0.2 x)\/P x (s0.1,s0.2 x) (s0.1,!s0.2 x))/\P p (!s0.1,s0.2 p) (s,a)
def c3a_R1.mono{b:Z n}{p:Fin n}{a:L}(c:∀i u v,P i u v->b i u v)(r:c3a_R1 P s0 p a):c3a_R1 b s0 p a:=⟨r.s,r.l,r.t,r.q,AT c r.vt,r.lp,r.le,r.nq,r.z,λq h=>let⟨g,e,j,f⟩:=r.hq q h;⟨g,e,j.elim (λh=>.inl (c q _ _ h)) (λh=>.inr (c q _ _ h)),c p _ _ f⟩⟩
lemma H6{se:Uh n}{e:VI n}{p:Fin n}{a:L}(af:H P s0 e se)(ha:se.2 p=a):∃r:c3a_R1 (J e) s0 p a,(∀j≠p,∃ch,AP (J e) j (r.l j) ch (se.2 j))/\(2<=r.t.length->J e p (!s0.1,s0.2 p) (r.s,a)/\∀(k:Z n),(∀i u v,J e i u v->k i u v)->∀su',k p (!s0.1,s0.2 p) (su',a)->∃tr',tr'.length=r.t.length/\H k s0 tr' (su',r.l)):=by{have hu:=Ap af;by_cases h0:s0.2 p=a;{exact⟨⟨s0.1,s0.2,[],Uj,rfl,h0,by simp,λ_ _ _=>rfl,λ_=>⟨rfl,rfl,rfl,rfl⟩,by simp⟩,λj _=>⟨AN j e,AM hu j⟩,by simp⟩};{obtain⟨ad,o,mp,u,A,hp,am,ar,G,O,w,aa,aw,an⟩:=Fl af h0 ha;have ap:J e p (mp.s1,s0.2 p) (mp.s2,a):=⟨mp,by rw[A];simp,G,Vm rfl w,Vm rfl aa⟩;by_cases hs:u.1=s0.1;{exact⟨⟨mp.s2,update s0.2 p a,[⟨p,s0.1,s0.2 p,mp.s2,a⟩],Uj,⟨rfl,rfl,by rwa[<-hs,<-O],Vm rfl rfl⟩,by simp,by simp,by grind,λh=>Vx h h0,by simp⟩,λj h=>⟨AN j e,by dsimp only;rw[Uv h];exact AM hu j⟩,by simp⟩};{obtain⟨p0,p1,c,u0,g,aj,_,V,ai,aq,ae,_,av⟩:=Ea hp (Vo hs);have f:∀x∈ad,x∈e:=λx hx=>by{rw[A];simp[hx]};have hmu':J e p (!s0.1,s0.2 p) (mp.s2,a):=by{rwa[show mp.s1=!s0.1 from O.trans (Bi hs)]at ap};let q:=c.tid;have Y:J e q (s0.1,c.l1) (!s0.1,c.l2):=⟨c,f c (by rw[g];simp),rfl,Vm ai rfl,Vm aq rfl⟩;have R:c.l1≠s0.2 q->J e q (s0.1,s0.2 q) (s0.1,c.l1):=λh=>by{have:=De aj V (by rw[ae];exact h.symm);rw[ae]at this;exact Au (λx hx=>f x (by rw[g];simp[hx])) q _ _ this};obtain⟨tn,aA,au⟩:=F7 (P:=J e) (s:=s0.1) (l:=s0.2) (p:=q) (a:=s0.2 q) (b:=c.l1) rfl (λh=>R h.symm);have ac:H (J e) s0 (tn++[⟨q,s0.1,c.l1,!s0.1,c.l2⟩]) (!s0.1,update s0.2 q c.l2):=by{have:=Bg au (A7 Y (by simp));rwa[update_idem]at this};have z:q=p->c.l2=s0.2 q:=λh=>by{rw[h];exact(ar c (by rw[g];simp) h).2};have y:update s0.2 q c.l2 p=s0.2 p:=if h:q=p then by have h':=z h;rw[h]at h' ⊢;simpa using h' else Uv (Vo h) _ _;let U:=update (update s0.2 q c.l2) p a;let qo:Ug (Fin n):=if c.l2=s0.2 q then Uj else T q;refine⟨⟨mp.s2,U,tn++[⟨q,s0.1,c.l1,!s0.1,c.l2⟩]++[⟨p,!s0.1,s0.2 p,mp.s2,a⟩],qo,Bg ac (A7 hmu' y),by simp[U],by simp;omega,by grind,λh=>Vx h h0,λq' hq'=>?_⟩,λj X=>?_,λ_=>⟨hmu',λk hQ su' hsu'=>⟨tn++[⟨q,s0.1,c.l1,!s0.1,c.l2⟩]++[⟨p,!s0.1,s0.2 p,su',a⟩],by simp,Bg (AT hQ ac) (A7 hsu' y)⟩⟩⟩;{by_cases m:c.l2=s0.2 q;{simp[qo,m]at hq'};{simp only[qo,m,↓reduceIte,Vg]at hq';subst hq';have S:q≠p:=λh=>m (z h);have hq2':=Bi m;exact⟨S,by simp[U,update_of_ne S,hq2'],if hql:c.l1=s0.2 q then .inl (by rwa[hql,hq2']at Y)else .inr ((Bi hql)▸R hql),hmu'⟩}};{by_cases hj:j=q;{have hmp':H P u (mp::o) se:=⟨O.symm,by rw[G,am,w],by rw[G];exact aw,an⟩;have hr:=AT (Au (tr2:=e) λx hx=>(U8.mp hx).elim (λh=>f x (by rw[g];simp[h])) (λh=>by rw[A];exact VB ad h)) (Ap (Bg av hmp'));exact⟨AN j (p1++mp::o),by subst hj;simpa[Ag,U,update_of_ne X,q]using AM hr q⟩};{exact⟨AN j e,by simp only[U,update_of_ne X,update_of_ne hj];exact AM hu j⟩}}}}}
def c3a_WP.eraseB{c:Ub n}{b e:Ua n}(w:c3a_WP P c b e){f:Fin n}(a:f∈w.B):c3a_WP P (c.erase f) b e where
 S0:=w.S0;S1:=w.S1;A:=w.A;B:=w.B.erase f
 d01:=w.d01;d0A:=w.d0A;d0B:=w.d0B.mono_right (UO _ _);d1A:=w.d1A;d1B:=w.d1B.mono_right (UO _ _);dAB:=w.dAB.mono_right (UO _ _)
 hO:=by
  ext j;have hO:=VC.mp w.hO j;simp only[mem_union,mem_erase,mem_filter,VG]at hO ⊢
  by_cases g:j=f
  . subst g;simp[UA.mp w.d0B a,UA.mp w.d1B a,UA.mp w.dAB a]
  . simpa[g]using hO
 h0:=w.h0;h1:=w.h1;hA:=w.hA;hB i hi:=w.hB i (UJ hi)
lemma Jz(hn:5<=n)(hs:An P s0 t tr)(hz:s0.2=λ_=>false){p:Fin n}(ha:Af (J tr p) false)(h1:AO (J tr p) true)(aP:(∃a,Ak (J tr p) false a)\/(∃a,Ak (J tr p) true a))(w:c3a_WP (J tr) (univ.erase p) (λ_=>false) t.2)(aC:w.A.card+2<=w.B.card\/(w.A.card+1<=w.B.card/\∃a1,Ak (J tr p) true a1)):tr.length<=3*n:=by{classical let s:=J tr;let G:VJ n s false:=⟨p,.alt1,ha⟩;have ax:p∉w.O:=by{rw[w.hOf];simp};(have an:=w.cL;have aA:w.A.card+1<=w.B.card:=by{obtain h|⟨h,_⟩:=aC<;>omega});have aq:w.B.card<=w.O.card:=UG UL;obtain⟨t1,a2,as⟩:=w.run1 G s0.1 false ax aA trivial;let k:=w.B.card-w.A.card+false.toNat-s0.1.toNat;let m:=G.afterFires k (Ad w.O t.2 (λ_=>false));have al:∀j≠p,m j=t.2 j:=λj e=>by{dsimp only[m];rw[G.afterFires_ne _ _ e];have:=VC.mp w.hO j;grind [Ad]};(have U:m p=decide (k % 2=1):=by{dsimp only[m];rw[CD G rfl,Ah ax];by_cases hk:k % 2=1<;>simp[hk]});have aE:∀Y:Ua n,(∀j≠p,Y j=t.2 j)->(t.1=false/\Y p=t.2 p)\/(t.1=true/\Y p=!t.2 p)->∃t2:VI n,t2.length<=1/\H s (false,Y) t2 t:=λY aW a3=>by{obtain⟨ht1',x⟩|⟨ht1',x⟩:=a3;{exact⟨[],Vk _,Vm ht1'.symm (funext λj=>by grind)⟩};{obtain⟨g,i,f⟩:=C7 ha Y;exact⟨g,by omega,BH f ht1'.symm λj=>if h:j=p then by subst h;simp[x]else by simp[h,aW j h]⟩}};have aT:t1.length<=2*(n-1):=by{have hc:G.kind.cost=1:=rfl;rw[a2,hc];dsimp only[c3a_WP.O]at an aq;simp only[toNat_false,one_mul];omega};by_cases aL:(t.1=false/\m p=t.2 p)\/(t.1=true/\m p=!t.2 p);{obtain⟨t2,aS,aw⟩:=aE m al aL;exact F5 hs rfl hz (Bg as aw) (by simp only[U9];omega)};(have av:(t.1=false/\update m p (!(m p)) p=t.2 p)\/(t.1=true/\update m p (!(m p)) p=!t.2 p):=by{simp only[update_self];cases a:t.1<;>cases b:m p<;>cases c:t.2 p<;>simp_all});have ab:∀g:VI n,H s (s0.1,λ_=>false) g (false,update m p (!(m p)))->g.length<=2*n+4->tr.length<=3*n:=λg f i=>by{obtain⟨t2,aS,aw⟩:=aE _ (λj h=>by rw[Uv h];exact al j h) av;exact F5 hs rfl hz (Bg f aw) (by simp only[U9];omega)};obtain⟨X,af⟩:=Uu.mp (by omega:0<w.B.card);let w':=w.eraseB af;have z:X≠p:=λh=>ax (by simp[h▸af]);have hpO':p∉w'.O:=by{rw[w'.hOf];simp};have hb0O':X∉w'.O:=by{rw[w'.hOf];simp};have a4:w'.A.card=w.A.card:=rfl;have aG:w'.B.card+1=w.B.card:=by{dsimp only[w',c3a_WP.eraseB];rw[Uq af];omega};have ai:w'.O.card+1=w.O.card:=by{rw[w'.cS,w.cS];dsimp only[w',c3a_WP.eraseB]at aG ⊢;omega};have q:∀j≠p,j≠X->Ad w'.O t.2 (λ_=>false) j=t.2 j:=λj e o=>by{have:=VC.mp w'.hO j;grind [Ad]};have aj:∀(tp:VI n)(Y:Ua n),H s (s0.1,λ_=>false) tp (true,Y)->tp.length<=2*n+3->Y p=!(m p)->Y X=false->(∀j≠p,j≠X->Y j=t.2 j)->tr.length<=3*n := λtp Y aa lp x ae hr=>ab (tp++[⟨X,true,false,false,t.2 X⟩]) (Bg aa (by have h:=A7 (w.hB X af) ae;exact BH h rfl λj=>by grind)) (by simp only[U9,Vc,Vd];omega);by_cases ag:∃a1,Ak (s p) true a1;({obtain⟨a1,ay⟩:=ag;by_cases y:m p=!a1;{obtain⟨g,i,f⟩:=C7 ha m;obtain⟨tq,lq,R⟩:=Gm ay (l:=update m p (!(m p))) (by simp[y]);exact ab (t1++g++tq) (Cv as f R) (by simp only[U9,i];omega)};{have r:m p=a1:=by{rw[<-UY a1];exact Bi y};have ac:∀(g:VI n)(i:Ua n),H s (s0.1,λ_=>false) g (false,i)->g.length<=2*n+2->i p=a1->i X=false->(∀j≠p,j≠X->i j=t.2 j)->tr.length<=3*n:=λg i f aX x ae hr=>by{obtain⟨aV,aZ,aD⟩:=C7 ha i;exact aj (g++aV) _ (Bg f aD) (by simp only[U9,aZ];omega) (by simp[x,r]) (by simp[z,ae]) (λj e o=>by simp[e,hr j e o])};have V:∀(g:VI n)(i:Ua n),H s (s0.1,λ_=>false) g (true,i)->g.length<=2*n->i p=a1->i X=false->(∀j≠p,j≠X->i j=t.2 j)->tr.length<=3*n:=λg i f aX x ae hr=>by{obtain⟨tq,lq,R⟩:=Gm ay x;exact ac (g++tq) i (Bg f R) (by simp only[U9];omega) x ae hr};by_cases aH:w'.A.card+1<=w'.B.card;({obtain⟨tp,au,aa⟩:=w'.run1 G s0.1 true hpO' aH trivial;have aK:w'.B.card-w'.A.card+true.toNat-s0.1.toNat=k:=by{simp only[k,toNat_false,toNat_true];omega};exact V tp _ aa (by rw[au,aK];dsimp only[c3a_WP.O]at ai an aq;simp only[G,PumpKind.cost,k,toNat_false,one_mul];omega) (by rw[aK,CD G rfl,Ah hpO',<-r,U];by_cases hk:k % 2=1<;>simp[hk]) (by rw[G.afterFires_ne _ _ z,Ah hb0O']) (λj e o=>by rw[G.afterFires_ne _ _ e];exact q j e o)});{have hAB':w'.A.card=w'.B.card:=by{omega};have aI:k=1-s0.1.toNat:=by{simp only[k,toNat_false];omega};cases S:s0.1;{have aF:a1=true:=by{rw[<-r,U,aI,S];rfl};obtain⟨tm,bd,aR⟩:=w'.ebwF1 false hpO' (v:=true) (c:=1) (λl hl=>let⟨g,i,f⟩:=C7 ha l;⟨g,i.le,by simpa[hl]using f⟩) hAB';exact V tm _ (by rw[S];exact aR) (by omega) (by simp[aF]) (by rw[Uv z,Ah hb0O']) (λj e o=>by rw[Uv e];exact q j e o)};{have am:a1=false:=by{rw[<-r,U,aI,S];rfl};obtain⟨tb,bc,aU⟩:=w'.ebwF1 true hpO' (v:=false) (c:=2) (λl hl=>let⟨g,i,f⟩:=Gm ay (hl.trans am.symm);⟨g,i,by rw[<-hl,update_eq_self];exact f⟩) hAB';exact ac tb _ (by rw[S];exact aU) (by omega) (by simp[am]) (by rw[Uv z,Ah hb0O']) (λj e o=>by rw[Uv e];exact q j e o)}}}});{have ap:Af (s p) true:=h1.resolve_left ag;obtain⟨a0,az⟩:=aP.resolve_right ag;have a5:w.A.card+2<=w.B.card:=aC.resolve_right λ⟨_,h⟩=>ag h;by_cases y:m p=a0;{obtain⟨tq,lq,R⟩:=Gm az y;obtain⟨g,i,f⟩:=C7 ap m;exact ab (t1++tq++g) (Cv as R f) (by simp only[U9,i];omega)};{obtain⟨tp,au,aa⟩:=w'.run1 G s0.1 false hpO' (by omega) trivial;let k':=w'.B.card-w'.A.card+false.toNat-s0.1.toNat;let lp:=G.afterFires k' (Ad w'.O t.2 (λ_=>false));(have:s0.1.toNat<=1:=by{cases s0.1<;>simp});have hk':k'+1=k:=by{simp only[k',k,toNat_false];omega};(have ak:lp p=!(m p):=by{dsimp only[lp];rw[CD G rfl,Ah hpO',U];have:(k' % 2=1)↔¬(k % 2=1):=(by omega);by_cases hk:k % 2=1<;>simp[hk,this]});obtain⟨tq,lq,R⟩:=Gm az (l:=lp) (by rw[ak];exact(Bi (Vo y)).symm);exact aj (tp++tq) lp (Bg aa R) (by dsimp only[c3a_WP.O]at ai an aq;simp only[U9,au,G,PumpKind.cost,toNat_false,one_mul];omega) ak (by dsimp only[lp];rw[G.afterFires_ne _ _ z,Ah hb0O']) (λj e o=>by dsimp only[lp];rw[G.afterFires_ne _ _ e];exact q j e o)}}}
end
lemma EM{n:ℕ}(z:5<=n){P:Z n}{x t:Uh n}{b:VI n}(c:An P x t b)(r:x.2=D){p:Fin n}(e:Af (J b p) K)(G:AO (J b p) Q)(f:(∃a,Ak (J b p) K a)\/(∃a,Ak (J b p) Q a)){g S1 A B:Ub n}(q:Disjoint g S1)(o:Disjoint g A)(l:Disjoint g B)(k:Disjoint S1 A)(m:Disjoint S1 B)(j:Disjoint A B)(h:g∪S1∪A∪B=(univ.erase p).filter (λi=>decide (K≠t.2 i)))(w:∀i∈g,J b i Ab (K,t.2 i))(v:∀i∈S1,J b i Ui (Q,t.2 i))(O:∀i∈A,J b i Ab (Q,t.2 i))(y:∀i∈B,J b i Ui (K,t.2 i))(s:A.card+2<=B.card\/(A.card+1<=B.card/\∃a1,Ak (J b p) Q a1)):b.length<=3*n:=Jz z c r e G f ⟨g,S1,A,B,q,o,l,k,m,j,h,w,v,O,y⟩ s
lemma Df{n:ℕ}(U:5<=n){P:Z n}{G t:Uh n}{b:VI n}(c:An P G t b)(w:G.2=D){p:Fin n}(e:Af (J b p) Q)(V:AO (J b p) K)(f:(∃a,Ak (J b p) K a)\/(∃a,Ak (J b p) Q a)){g S1 A B:Ub n}(r:Disjoint g S1)(l:Disjoint g A)(o:Disjoint g B)(m:Disjoint S1 A)(q:Disjoint S1 B)(k:Disjoint A B)(j:g∪S1∪A∪B=(univ.erase p).filter (λi=>decide (K≠t.2 i)))(z:∀i∈g,J b i Ab (K,t.2 i))(x:∀i∈S1,J b i Ui (Q,t.2 i))(R:∀i∈A,J b i Ab (Q,t.2 i))(S:∀i∈B,J b i Ui (K,t.2 i))(s:B.card+2<=A.card\/(B.card+1<=A.card/\∃y,Ak (J b p) K y)):b.length<=3*n:=by{have O:(b.map AH).length<=3*n:=Jz U (Ba c) w (DM.mpr e) (ID.mpr V) (f.elim (λ⟨a,h⟩=>.inr ⟨a,Fj.mpr h⟩) (λ⟨a,h⟩=>.inl ⟨a,Fj.mpr h⟩)) (c3a_WP.sw ⟨g,S1,A,B,r,l,o,m,q,k,j,z,x,R,S⟩) (s.elim .inl λ⟨h,y,v⟩=>.inr ⟨h,y,Fj.mpr v⟩);simpa using O}
section
variable {n : ℕ} {P : Z n} {s0 t : Uh n} {tr : VI n}
lemma GT{k:Ub n}{x G:Ua n}(w:c3a_WP P k x G)(a:Ub n)(lu lv:Ua n)(ab:a⊆k)(R:∀j∈k,j∉a->lu j=x j/\lv j=G j)(S:∀j∈a,lu j≠lv j->∃g l,P j (g,lu j) (l,lv j)):∃(U:c3a_WP P k lu lv)(z v:Ub n),z⊆a/\v⊆a/\U.A=(w.A \ a)∪z/\U.B=(w.B \ a)∪v/\(∀i∈z,lu i≠lv i/\P i (K,lu i) (Q,lv i))/\(∀i∈v,lu i≠lv i):=by{classical obtain⟨b⟩:=c3a_WP.part (P:=P) a lu lv S;have c:∀{X:Ub n},X⊆b.O->X⊆a:=λs i f=>(Ul.mp (b.hOf▸s f)).1;have e:∀{X Y XD YD:Ub n},Disjoint X Y->Disjoint XD YD->XD⊆a->YD⊆a->Disjoint ((X \ a)∪XD) ((Y \ a)∪YD):=λh1 V g l=>by{grind [Finset.disjoint_left]};have h:∀{X XD:Ub n}{g l:L},X⊆w.O->(∀i∈X,P i (g,x i) (l,G i))->(∀i∈XD,P i (g,lu i) (l,lv i))->∀i∈(X \ a)∪XD,P i (g,lu i) (l,lv i):=λr s y i f => (Un.mp f).elim (λh1=>by have⟨e1,e2⟩:=R i (Ul.mp (w.hOf▸r (mem_sdiff.mp h1).1)).1 (mem_sdiff.mp h1).2;rw[e1,e2];exact s i (mem_sdiff.mp h1).1) (y i);have m:∀i∈b.O,lu i≠lv i:=λi f=>by{rw[b.hOf,Ul]at f;exact Vq f.2};have s0:b.S0⊆a:=c (by grind);have g:b.S1⊆a:=c (by grind);have o:b.A⊆a:=c (by grind);have q:b.B⊆a:=c (by grind);exact⟨⟨(w.S0 \ a)∪b.S0,(w.S1 \ a)∪b.S1,(w.A \ a)∪b.A,(w.B \ a)∪b.B,e w.d01 b.d01 s0 g,e w.d0A b.d0A s0 o,e w.d0B b.d0B s0 q,e w.d1A b.d1A g o,e w.d1B b.d1B g q,e w.dAB b.dAB o q,by ext i;have h1:=VC.mp w.hO i;have V:=VC.mp b.hO i;simp only[mem_union,mem_sdiff,mem_filter,VG]at h1 V ⊢;grind,h (by grind) w.h0 b.h0,h (by grind) w.h1 b.h1,h (by grind) w.hA b.hA,h (by grind) w.hB b.hB⟩,b.A,b.B,o,q,rfl,rfl,λi f=>⟨m i (by simp[f]),b.hA i f⟩,λi f=>m i (by simp[f])⟩}
lemma GU(v:An P s0 t tr){p:Fin n}{a0:L}(b:VJ n (J tr) K)(e:b.tid=p)(a:b.kind.activeBit=T a0){su sv:L}{lu lv:Ua n}{t1 t3:VI n}(l:H (J tr) s0 t1 (su,lu))(o:H (J tr) (sv,lv) t3 t)(c:lu p=a0)(i:lv p=a0)(f:c3a_WP (J tr) (univ.erase p) lu lv)(g:f.A.card+1<=f.B.card)(k:(t1.length:ℤ)+(t3.length:ℤ)+(1+(b.kind.cost:ℤ))*((n-1:ℕ):ℤ)+(b.kind.cost:ℤ)*((sv.toNat:ℤ)-(su.toNat:ℤ))<=3*(n:ℤ)):tr.length<=3*n:=by{obtain⟨y,x,j⟩:=f.run1 b su sv (by rw[e,f.hOf];simp) g (by simp[PumpSpec.ready,a,e,c]);(have q:b.kind.isAlt=K:=by{cases m:b.kind<;>rw[m]at a<;>simp[PumpKind.activeBit,PumpKind.isAlt]at a ⊢});(have h:b.kind.cost=1\/b.kind.cost=2:=by{cases m:b.kind<;>rw[m]at a<;>simp[PumpKind.activeBit,PumpKind.cost]at a ⊢});rw[b.afterFires_of_not_alt q,f.ov (c.trans i.symm)]at j;have s:=f.cL;have w:=f.cS;dsimp only[c3a_WP.O]at s w;(have:su.toNat<=1:=by{cases su<;>simp});(have:sv.toNat<=1:=by{cases sv<;>simp});exact Hj v (Cv l j o) (by simp only[U9,x];obtain r|r:=h<;>rw[r]at k ⊢<;>omega)}
lemma Ln(z:An P s0 t tr)(c:s0.1=K)(v:s0.2=D){p q:Fin n}(x:q≠p)(k:t.2 q=K)(f:AU (J tr q) K K)(w:c3a_WP (J tr) (univ.erase p) (D) t.2)(G:w.A.card+2<=w.B.card):tr.length<=3*n:=by{classical have l:p∉w.O:=by{rw[w.hOf];simp};let g:=update (D) p (t.2 p);have b:∀{X:Ub n},X⊆w.O->∀i∈X,g i=K:=λR i a=>by{simp[g,show i≠p from λh=>l (h▸R a)]};let y:c3a_WP (J tr) (univ.erase q) g t.2:=⟨w.S0,w.S1,w.A,w.B,w.d01,w.d0A,w.d0B,w.d1A,w.d1B,w.dAB,by ext j;have:=VC.mp w.hO j;dsimp only[g];grind,λi a=>by rw[b (by grind) i a];exact w.h0 i a,λi a=>by rw[b (by grind) i a];exact w.h1 i a,λi a=>by rw[b (by grind) i a];exact w.hA i a,λi a=>by rw[b (by grind) i a];exact w.hB i a⟩;obtain⟨U,AD,_,o,_,Y,S,_,_⟩:=GT y {p} (D) t.2 (by simp[x.symm]) (λj _ s=>⟨by simp[g,show j≠p by simpa using s],rfl⟩) (λj s V=>by rw[mem_singleton.mp s]at V ⊢;have:=AV z.1 (i:=p) (by rwa[v]);rwa[v]at this);have⟨m,e⟩:=H5 Y S;have:=UG o;have r:w.B∩{p}=∅:=by{ext j;grind};dsimp only[y]at m e;rw[r,card_empty]at e;exact GU z (p:=q) (a0:=K) ⟨q,.pres2A K,f⟩ rfl rfl (su:=K) (sv:=t.1) (lu:=D) (lv:=t.2) (t1:=[]) (t3:=[]) (by rw[show s0=(K,D) from Vm c v];rfl) rfl rfl k U (by simp at this;omega) (by have:=q.isLt;cases t.1<;>simp only[PumpKind.cost,Vd,toNat_false,toNat_true]<;>omega)}
lemma Ki(s:H P s0 tr t){p:Fin n}{d a:L}(U:Ak (J tr p) d a) :
 ∃(e:c3a_R1 (J tr) s0 p a) (b:c3a_R1 (Aq (J tr)) t p a),∀j≠p,e.l j≠b.l j->∃x y,J tr j (x,e.l j) (y,b.l j):=by
 obtain⟨mp,X,m,r⟩:=Es U;obtain⟨A,o,f⟩:=Va X;obtain⟨q,V,S⟩:=Ax.mp (f▸s)
 have c:q.2 p=a:=by obtain⟨_,l,_,_⟩:=S;rw[<-m,l,r]
 obtain⟨e,c1,_⟩:=H6 V c;obtain⟨b,c3,_⟩:=H6 (Bk S) c
 have G:∀x∈A,x∈tr:=λx g=>by rw[f];simp[g]
 have z:∀x∈mp::o,x∈tr:=λx g=>by rw[f];exact VB A g
 exact⟨e.mono (Au G),b.mono (λi u v h=>by rw[DW]at h;exact Au z i v u h),
  λj O R=>by
   dsimp only[c3a_R1.mono]at R;obtain⟨x1,k⟩:=c1 j O;obtain⟨Y,w⟩:=c3 j O
   have hx3':AP (Aq (J (mp::o))) j (b.l j) Y (q.2 j):=(DW (mp::o))▸w
   exact AK (Bq.mpr ⟨q.2 j,Dq (λ_ _=>Au G j _ _) k,Dq (λ_ _=>Au z j _ _) (EU hx3')⟩) R⟩
lemma Kj(s:H P s0 tr t)(R:s0.2=D){p:Fin n}{d a:L}(y:Ak (J tr p) d a)(w:c3a_WP (J tr) (univ.erase p) (D) t.2):∃(c:c3a_R1 (J tr) s0 p a)(e:c3a_R1 (Aq (J tr)) t p a)(o:c3a_WP (J tr) (univ.erase p) c.l e.l)(f k:Ub n),let b:=c.q.toFinset∪e.q.toFinset;f⊆b/\k⊆b/\o.A=(w.A \ b)∪f/\o.B=(w.B \ b)∪k/\(∀i∈f,c.l i≠e.l i/\J tr i (K,c.l i) (Q,e.l i))/\(∀i∈k,c.l i≠e.l i):=by{classical obtain⟨c,e,U⟩:=Ki s y;let b:=c.q.toFinset∪e.q.toFinset;have m:∀j∈b,j≠p:=λj r=>(Un.mp r).elim (λh=>(c.hq j (Vf.mp h)).1) (λh=>(e.hq j (Vf.mp h)).1);obtain⟨o,f,k,X,O,V,z,v,G⟩:=GT w b c.l e.l (λj r=>Um.mpr ⟨m j r,Uo j⟩) (λj x g=>⟨by rw[c.nq j (by grind) (by grind [Option.mem_toFinset]),R],e.nq j (by grind) (by grind [Option.mem_toFinset])⟩) (λj g S=>U j (m j g) S);exact⟨c,e,o,f,k,X,O,V,z,v,G⟩}
lemma Kk{o:Z n}{p:Fin n}{a:L}(b:c3a_R1 o s0 p a)(c:c3a_R1 (Aq o) t p a)(A:s0.2=D)(e m:Ub n)(y:∀x∈e,t.2 x=Q)(i:m⊆b.q.toFinset∪c.q.toFinset)(r:∀x∈m,b.l x≠c.l x):(b.q≠c.q\/b.q=Uj\/c.q=Uj->Disjoint (e∩(b.q.toFinset∪c.q.toFinset)) m)/\(e∩(b.q.toFinset∪c.q.toFinset)).card+m.card<=2:=by{(have U:b.q.toFinset.card<=1:=by{cases b.q<;>simp});(have G:c.q.toFinset.card<=1:=by{cases c.q<;>simp});(have z:b.q≠c.q\/b.q=Uj\/c.q=Uj->Disjoint (e∩(b.q.toFinset∪c.q.toFinset)) m:=λf=>UB.mpr λx w g=>by{have j:=y x (Up.mp w).1;rcases Un.mp (i g)with O|S;({have h1':=b.hq x (Vf.mp O);exact r x g (by rw[h1'.2.1,A,c.nq x h1'.1 (λh=>by obtain k | k | k:=f<;>simp_all),j];rfl)});{have h3':=c.hq x (Vf.mp S);exact r x g (by rw[b.nq x h3'.1 (λh=>by obtain k | k | k:=f<;>simp_all),A,h3'.2.1,j];rfl)}});refine⟨z,?_⟩;by_cases v:(b.q.toFinset∪c.q.toFinset).card<=1;{have:=UG (inter_subset_right (s₁ := e) (s₂ := b.q.toFinset∪c.q.toFinset));have:=UG i;omega};{have f:b.q≠c.q:=λR=>v (by rw[R,union_idempotent];exact G);rw[<-UE (z (.inl f))];exact(UG (union_subset inter_subset_right i)).trans ((card_union_le _ _).trans (by omega))}}
lemma GV(hn:5<=n)(hs:An P s0 t tr)(G:s0.2=D){p:Fin n}{a0:L}(ad:Ai (J tr p) K a0)(w:c3a_WP (J tr) (univ.erase p) (D) t.2)(ai:c3a_SB w)(al:w.A.card+3<=w.B.card\/(w.A.card+2<=w.B.card/\s0.1=K/\∀j≠p,¬Af (J tr j) K)):tr.length<=3*n:=by{classical let X:=J tr;obtain⟨e,c,w',U,_,ac,_,eA,eB,pA,_⟩:=Kj hs.1 G (.inl ad) w;set O:=e.q.toFinset∪c.q.toFinset;have⟨ap,aq⟩:=H5 eA eB;by_cases z:∃q,e.q=T q/\q≠p/\s0.1=K/\w.A.card+2<=w.B.card/\T q≠c.q/\q∈U/\AU (X q) K K;{obtain⟨q,S,o,a,m,R,r,ae⟩:=z;have b:=(e.hq q S).2.1;rw[G]at b;exact Ln hs a G o (by rw[<-c.nq q o R];have g:=(pA q r).1;rw[b]at g;exact(Bi g.symm)) ae w m};(have i:(w.B∩O).card+U.card<=if s0.1=K/\w.A.card+2<=w.B.card/\∀j≠p,¬Af (X j) K then 1 else 2:=by{split_ifs with ag;({obtain⟨a,m,f⟩:=ag;have y:∀q,e.q=T q->q∉w.B:=λq S an=>by{have k:=(e.hq q S).2.2.1;rw[a,G]at k;have:=w.tT q (by grind);have:=ai q an;simp_all};have Y:∀q,e.q=T q->T q≠c.q->q∉U:=λq S R r=>by{obtain⟨o,b,k,_⟩:=e.hq q S;rw[a,G]at k;rw[G]at b;obtain⟨g,v⟩:=pA q r;have ah:c.l q=K:=by{rw[b]at g;exact Bi g.symm};rw[b,ah]at v;simp only[UX]at k v;exact k.elim (λh=>f q o ⟨h,v⟩) (λh=>z ⟨q,S,o,a,m,R,r,⟨h,v⟩⟩)};have ab:w.B∩O⊆c.q.toFinset:=λx hx=>by{by_contra h;exact y x (Vf.mp ((Un.mp (Up.mp hx).2).resolve_right h)) (Up.mp hx).1};have ao:U⊆c.q.toFinset:=λx hx=>by{by_contra h;exact Y x (Vf.mp ((Un.mp (ac hx)).resolve_right h)) (λhe=>h (Vf.mpr he.symm)) hx};have hd:Disjoint (w.B∩O) U:=UB.mpr λx V aj=>(pA x aj).1 (by have h3:=c.hq x (Vf.mp (ab V));rw[e.nq x h3.1 (λh=>y x h.symm (Up.mp V).1),G,h3.2.1,w.tT x (by grind)];rfl);rw[<-UE hd];exact(UG (union_subset ab ao)).trans (by cases c.q<;>simp)});{exact(Kk e c G w.B U (λx h=>w.tT x (by grind)) ac (λx h=>(pA x h).1)).2}});(have hBA':w'.A.card+1<=w'.B.card:=al.elim (λh3=>by split_ifs at i<;>omega) (λ⟨h2,a,f⟩=>by rw[Vu ⟨a,h2,f⟩]at i;omega));exact GU hs (p:=p) (a0:=a0) ⟨p,.pres1 a0,ad⟩ rfl rfl e.vt (Bk c.vt) e.lp c.lp w' hBA' (by have:c.s.toNat<=1:=(by cases c.s<;>simp);have:=e.le;have:=c.le;simp only[PumpKind.cost,List.length_map,List.length_reverse];omega)}
end
lemma Eb{n:ℕ}(z:5<=n){P:Z n}{s t:Uh n}{a:VI n}(b:An P s t a)(o:s.2=D){p:Fin n}{G:L}(q:Ai (J a p) K G){c S1 A B:Ub n}(m:Disjoint c S1)(l:Disjoint c A)(h:Disjoint c B)(g:Disjoint S1 A)(k:Disjoint S1 B)(f:Disjoint A B)(e:c∪S1∪A∪B=(univ.erase p).filter (λi=>decide (K≠t.2 i)))(w:∀i∈c,J a i Ab (K,t.2 i))(v:∀i∈S1,J a i Ui (Q,t.2 i))(O:∀i∈A,J a i Ab (Q,t.2 i))(y:∀i∈B,J a i Ui (K,t.2 i)/\¬J a i Ab (K,t.2 i)/\¬J a i Ui (Q,t.2 i)/\¬J a i Ab (Q,t.2 i))(r:A.card+3<=B.card\/(A.card+2<=B.card/\s.1=K/\∀j≠p,¬Af (J a j) K)):a.length<=3*n:=GV z b o q ⟨c,S1,A,B,m,l,h,g,k,f,e,w,v,O,λi x=>(y i x).1⟩ (λi x=>(y i x).2) r
section
variable {n : ℕ} {P : Z n} {s0 t : Uh n} {tr : VI n}
structure c3a_R3A {n : ℕ} (U : Z n) (t : Uh n) (p : Fin n) (d a : L) where
 sv:L
 lv:Fin n->L
 t3:VI n
 q:Ug (Fin n)
 vt:H U (sv,lv) t3 t
 lp:lv p=a
 le:t3.length<=3
 sv_eq:(t3=[]/\sv=t.1)\/sv=d
 nq:∀j≠p,T j≠q->lv j=t.2 j
 hq:∀x,q=T x->x≠p/\lv x=!t.2 x/\(∃ch,AP U x false ch (lv x)) /\
  (U x (d,!t.2 x) (!d,t.2 x)\/(U x (!d,!t.2 x) (!d,t.2 x)/\(t.2 x=false->¬U x (d,false) (!d,true))))
lemma I4(Y:H P s0 tr t)(hz:s0.2=D){p:Fin n}{d a:L}(w:J tr p (d,a) (d,!a)):Nonempty (c3a_R3A (J tr) t p d a):=by{let r:=J tr;by_cases z:t.2 p=a;{exact⟨⟨t.1,t.2,[],Uj,rfl,z,by simp,.inl ⟨rfl,rfl⟩,λ_ _ _=>rfl,by simp⟩⟩};{have htp':=Bi z;let c:=update t.2 p a;have f:∀R:VI n,H r (d,c) R t->R.length<=3->Nonempty (c3a_R3A r t p d a):=λR X U => ⟨⟨d,c,R,Uj,X,by simp[c],U,.inr rfl,by grind,by simp⟩⟩;by_cases A:t.1=d;{exact f _ (BH (A7 w (l:=c) (by simp[c])) A.symm (by grind)) (by simp)};{have e:=Bi A;obtain⟨g,O,S,k,i,v⟩:=ME Y w (by simp[e]);rw[e,UY]at k;rw[e]at i;rw[hz]at v;by_cases j:g=p;{subst j;obtain⟨ta,la,V⟩:=F7 (P:=J tr) (s:=d) (a:=a) (b:=S) (p:=g) (l:=c) (by simp[c]) (λh=>by rw[Bi h.symm];exact w);obtain⟨tb,lb,m⟩:=F7 (l:=update (update c g S) g O) (by simp) i;exact f _ (BH (Cv V (A7 k (by simp)) m) e.symm (by grind)) (by simp;omega)};{by_cases y:S=t.2 g;{obtain⟨tb,lb,m⟩:=F7 (l:=update (update c p (!a)) g O) (by simp) i;exact f _ (BH (Cv (A7 w (l:=c) (by simp[c])) (A7 k (by grind)) m) e.symm (by grind)) (by simp;omega)};{have G:=Bi y;let x:=update (update t.2 g S) p a;by_cases o:O≠t.2 g/\t.2 g=K/\r g (d,K) (!d,Q);{have hnf':r g (!d,Q) (!d,K):=by{have:=(Bi o.1)▸i o.1;simpa[o.2.1]using this};exact f _ (BH (Cv (A7 w (l:=c) (by simp[c])) (A7 o.2.2 (by grind)) (A7 hnf' (by simp))) e.symm (by grind)) (by simp)};{obtain⟨tb,lb,m⟩:=F7 (l:=update (update x p (!a)) g O) (by simp) i;exact⟨⟨d,x,_,T g,BH (Cv (A7 w (l:=x) (by simp[x])) (A7 k (by grind)) m) e.symm (by grind),by simp[x],by simp;omega,.inr rfl,by grind,λq hq=>by simp only[Vg]at hq;subst hq;exact⟨j,by grind,by simpa[x,j]using v,if hl1t:O=t.2 g then .inl (by rwa[G,hl1t]at k)else .inr ⟨(Bi hl1t)▸i hl1t,λhf hu=>o ⟨hl1t,hf,hu⟩⟩⟩⟩⟩}}}}}}
lemma Kl(hs:An P s0 t tr)(hz:s0.2=D){p:Fin n}{a0:L}(O:AU (J tr p) false a0)(ap:∀j≠p,¬Af (J tr j) false)(w:c3a_WP (J tr) (univ.erase p) (D) t.2)(aq:c3a_SB w)(Y:w.A.card+2<=w.B.card\/(w.A.card+1<=w.B.card/\(s0.1=false\/a0=false))):tr.length<=3*n:=by{classical let r:=J tr;let p0:VJ n r false:=⟨p,.pres2A a0,O⟩;(have ay:w.A.card+1<=w.B.card:=by{obtain h|⟨h,_⟩:=Y<;>omega});obtain⟨b⟩:=I4 hs.1 hz O.1;(have al:(b.t3.length:ℤ)+2*(b.sv.toNat:ℤ)<=3:=b.sv_eq.elim (λ⟨R,_⟩=>by rw[R];cases b.sv<;>simp) (λR=>by rw[R];have:=b.le;simp;omega));have c:∀q,b.q=T q->q∉w.B:=λq hq aw=>by{have⟨_,_,_,hc⟩:=b.hq q hq;have o:=w.tT q (by grind);have:=aq q aw;simp_all};(have ad:∀q,b.q=T q->∀f:Ua n,f q=false->f q≠b.lv q->r q (false,f q) (true,b.lv q)->False:=λq hq f au v s=>by{(have⟨an,V,_,hc⟩:=b.hq q hq;have o:t.2 q=false:=by{cases h:t.2 q<;>simp_all});rw[au,V,o]at s;simp only[UX]at s;exact hc.elim (λR=>by rw[o]at R;exact ap q an ⟨s,R⟩) (λ⟨_,h2⟩=>h2 o s)});have m:∀(y:Ub n)(su:L)(f:Ua n)(t1:VI n),y⊆w.B->w.A.card+1+y.card<=w.B.card->H r (s0.1,D) t1 (su,f)->f p=a0->(t1.length:ℤ)-2*(su.toNat:ℤ)<=0->(∀j∈y,f j=t.2 j)->(∀j≠p,j∉y->f j=false)->tr.length<=3*n:=λy su f t1 G hBA' aG ac aK x i=>by{let aa:=y∪b.q.toFinset;have a:∀j∈y,j≠p/\T j≠b.q:=λj l=>⟨by have:=VC.mp w.hO j;grind,λh=>c j h.symm (G l)⟩;obtain⟨w',AD,_,am,_,eA,eB,pA,_⟩:=GT w aa f b.lv (λj l=>Um.mpr ⟨(Un.mp l).elim (λh=>(a j h).1) (λh=>(b.hq j (Vf.mp h)).1),Uo j⟩) (λj aH af=>⟨i j (by grind) (by grind),b.nq j (by grind) (by grind [Option.mem_toFinset])⟩) (λj af v=>(Un.mp af).elim (λh=>Vx ((x j h).trans (b.nq j (a j h).1 (a j h).2).symm) v) (λh=>by have e:=Vf.mp h;have⟨ak,_,⟨ch,ai⟩,_⟩:=b.hq j e;rw[i j ak (λh0=>c j e (G h0))]at v ⊢;exact AK ai v));have⟨X,aC⟩:=H5 eA eB;have ab:w.B∩aa⊆y:=λj l=>(Un.mp (Up.mp l).2).elim id λh=>Vx (Up.mp l).1 (c j (Vf.mp h));have U:AD=∅:=eq_empty_iff_forall_notMem.mpr λj l=>(Un.mp (am l)).elim (λh=>(pA j l).1 ((x j h).trans (b.nq j (a j h).1 (a j h).2).symm)) (λh=>let e:=Vf.mp h;ad j e f (i j (b.hq j e).1 (λh0=>c j e (G h0))) (pA j l).1 (pA j l).2);have:=UG ab;rw[U,card_empty]at X;exact GU hs p0 rfl (by simp[p0,PumpKind.activeBit]) (by rwa[show s0=(s0.1,D) from Vm rfl hz]) b.vt ac b.lp w' (by omega) (by have:=p.isLt;simp only[p0,PumpKind.cost]at al ⊢;omega)};cases k:a0;({exact m ∅ s0.1 (D) [] (empty_subset _) (by simp;omega) rfl k.symm (by cases s0.1<;>simp) (by simp) (λ_ _ _=>rfl)});{have z:r p Ab Aa:=by{simpa[k]using O.2};cases g:s0.1;{exact m ∅ true (update (D) p true) _ (empty_subset _) (by simp;omega) (by rw[g];exact A7 z rfl) (by rw[k];simp) (by simp) (by simp) (by grind)};{have az:w.A.card+2<=w.B.card:=by{obtain h|⟨_,h'⟩:=Y;exact h;simp[g,k]at h'};obtain⟨S,ag⟩:=Uu.mp (by omega:0<w.B.card);have aB:S≠p:=(by have:=VC.mp w.hO S;grind);have ae:=w.tT S (by grind);exact m {S} true (update (update (D) S true) p true) _ (singleton_subset_iff.mpr ag) (by simp;omega) (by rw[g];exact Bg (A7 (by simpa[ae]using w.hB S ag) rfl) (A7 z (by grind))) (by rw[k];simp) (by simp) (by grind) (by grind)}}}
lemma LN{p x y:Fin n}{a b:L}{l:Ua n}(e:x≠p)(c:y≠p)(i:y≠x)
 (f:l p=K) (k:l x=a) (o:l y=K)
 (h:P p Ui Aa) (g:P p Ac Ui)
 (r:P x (Q,a) (K,b)) (q:P y Ui Ac) :
 ∃m:VI n,m.length=4/\H P (Q,l) m (K,update (update l x b) y Q) :=
 ⟨_,rfl,BH (Bg (Cv (A7 h f) (A7 r (by rw[Uv e,k])) (A7 g (by rw[Uv e.symm,update_self])))
  (A7 q (by rw[Uv c,Uv i,Uv c,o]))) rfl (λj=>by grind)⟩
lemma GW(hn:5<=n)(hs:An P s0 t tr)(hz:s0.2=D){p:Fin n}{a0:L}(bi:AU (J tr p) false a0\/A3 (J tr p) false a0)(aL:∀j≠p,¬Af (J tr j) false)(w:c3a_WP (J tr) (univ.erase p) (D) t.2)(ar:c3a_SB w)(aG:w.A.card+2<=w.B.card\/(w.A.card+1<=w.B.card/\s0.1=false/\¬Af (J tr p) false)):tr.length<=3*n:=by{classical let c:=J tr;obtain bl|R:=bi;exact Kl hs hz bl aL w ar (aG.elim .inl λ⟨h,aJ,_⟩=>.inr ⟨h,.inl aJ⟩);{(have aX:w.A.card+1<=w.B.card:=by{obtain h|⟨h,_⟩:=aG<;>omega});by_cases am:w.A.card+2<=w.B.card\/t.1=true\/t.2 p=a0;{have hl:(Cw t tr).length<=3*n:=Kl (Hk hs hz) rfl (HQ.mpr R) (λj hj h=>aL j hj (Gn.mp h)) (w.rx1 (t:=t)) (ar.rx1 (t:=t)) (am.elim .inl λh=>.inr ⟨aX,h.elim (λaq=>.inl (by simp[aq])) (λao=>.inr (by simp[ao]))⟩);rwa[H4]at hl};{push Not at am;obtain⟨bk,a6,aZ⟩:=am;have⟨bq,aa,a1⟩:w.B.card=w.A.card+1/\s0.1=false/\¬Af (c p) false:=by{obtain h|⟨h,aJ,bg⟩:=aG;omega;exact⟨by omega,aJ,bg⟩};have aq:t.1=false:=UT.mpr a6;have htp':=Bi aZ;have Y:p∉w.O:=by{rw[w.hOf];simp};cases aT:a0;{have br:c p Ab Aa:=by{simpa[aT]using R.1};have ba:t.2 p=true:=by{simpa[aT]using htp'};let wp:c3a_WP c univ (D) t.2:=⟨w.S0,w.S1,insert p w.A,w.B,w.d01,disjoint_insert_right.mpr ⟨λh=>Y (by simp[h]),w.d0A⟩,w.d0B,disjoint_insert_right.mpr ⟨λh=>Y (by simp[h]),w.d1A⟩,w.d1B,Ux.mpr ⟨λh=>Y (by simp[h]),w.dAB⟩,by ext j;have:=VC.mp w.hO j;grind,w.h0,w.h1,λi hi=>(mem_insert.mp hi).elim (λh=>by subst h;rwa[ba]) (w.hA i),w.hB⟩;have bj:wp.A.card=w.B.card:=by{dsimp only[wp];rw[UD λh=>Y (by simp[h])];omega};obtain⟨tr',hl',ht'⟩:=wp.ebwF (.inl (by omega)) bj;have hc:wp.O.card<=n:=(card_le_univ _).trans (le_of_eq (Vl n));exact F5 hs aa hz (BH ht' aq.symm λj=>by have:=VC.mp wp.hO j;grind [Ad]) (by omega)};{rw[aT]at R htp';simp only[UW]at htp';obtain⟨b0,S⟩:=Uu.mp (by omega:0<w.B.card);have a9:t.2 b0=true:=w.tT b0 (by grind);have af:c b0 Ui Ac:=by{simpa[a9]using w.hB b0 S};let B':=w.B.erase b0;let a:=insert b0 (w.S0∪w.S1);have y:b0∉w.S0:=UA.mp w.d0B S;have r:b0∉w.S1:=UA.mp w.d1B S;have aC:b0≠p:=λh=>Y (by simp[h▸S]);have au:∀(e A' B'':Ub n)(f:VI n),A'⊆w.A->B''⊆w.B->A'.card=B''.card->Disjoint e (A'∪B'')->e∪(A'∪B'')=w.O->H c (false,D) f (false,Ad e t.2 (D))->f.length<=e.card+6->tr.length<=3*n:=λe A' B'' f aD aI bf aF hU al a3=>by{obtain⟨tp,bh,ao⟩:=FT A' B'' (w.dAB.mono aD aI) bf t.2 (Ad e t.2 (D)) (λi hi=>by rw[Ah (UA.mp aF (UH _ hi))];exact w.hA i (aD hi)) (λi hi=>by rw[Ah (UA.mp aF (UI _ hi))];exact w.hB i (aI hi));rw[<-C6,hU,w.ov htp'.symm]at ao;have:=w.cL;have:e.card+(A'.card+B''.card)=w.O.card:=by{rw[<-hU,UE aF,UE (w.dAB.mono aD aI)]};exact F5 hs aa hz (Bg al (BH ao aq.symm (λ_=>rfl))) (by simp only[U9,bh];omega)};(have X:∀f:VI n,H c (false,D) f (false,Ad a t.2 (D))->f.length<=w.S0.card+w.S1.card+7->tr.length<=3*n:=λf al a3 => au a w.A B' f Subset.rfl (UO _ _) (by dsimp only[B'];rw[Uq S];omega) (by have:=w.d0A;have:=w.d0B;have:=w.d1A;have:=w.d1B;have:=w.dAB;dsimp only[a,B'];grind [Finset.disjoint_left]) (by ext j;simp only[a,B',c3a_WP.O,mem_union,mem_insert,mem_erase];by_cases h:j=b0<;>simp[h,S];tauto) al (by dsimp only[a];rw[UD (by simp[y,r]),UE w.d01];omega));obtain⟨b,l1,U,z,aM,aw⟩:=KS hs.1 R.2 (by simp[aa]);rw[aa]at z aM;rw[hz]at aM;simp only[UX]at z;have av:∀{G:VI n},H c (false,D) G (true,D)->G.length<=2->tr.length<=3*n:=λ{_} ae aS=>by{obtain⟨bx,bs,a4⟩:=Fb (s:=true) w.d01.symm w.h1 w.h0 r y (q:=b0) (v:=true) (k:=1) (λl hl=>⟨_,le_rfl,A7 af hl⟩);exact X _ (Bg ae (BH a4 rfl (by dsimp only[a];grind [Ad]))) (by simp only[U9];omega)};(have ax:∀(g:b≠p){G:VI n},(∀l:Ua n,l b=false->H c (false,l) G (true,update l b true))->G.length<=2->b∉w.B->¬c b Ac Ui->(∃ch,AP c b true ch (t.2 b))->tr.length<=3*n:=λg {G} ae aS V aO hch1'=>by{have m:b≠b0:=λh=>V (h▸S);have aB:c p Ui Aa:=by{simpa using R.2};have as:c p Ac Ui:=by{simpa using R.1};let U:=update (Ad (w.S0∪w.S1) t.2 (D)) b true;have az:U p=false:=by{dsimp only[U];rw[Uv g.symm,Ah λh=>Y (UH _ (UH _ h))]};have ac:U b0=false:=by{dsimp only[U];rw[Uv m.symm,Ah (by simp[y,r])]};by_cases ah:b∈w.S0∪w.S1;{have an:t.2 b=true:=w.tT b (UH _ (UH _ ah));obtain⟨tm,bz,be⟩:=Fb (s:=false) (w.d01.mono (UO b _) (UO b _)) (λi hi=>w.h0 i (UJ hi)) (λi hi=>w.h1 i (UJ hi)) (notMem_erase _ _) (notMem_erase _ _) (q:=b) (v:=true) (k:=2) (λl hl=>⟨G,aS,ae l hl⟩);have:=UG (UO b w.S0);have:=UG (UO b w.S1);exact X _ (BH (Bg be (A7 af (by rw[Uv m.symm,Ah (by simp[y,r])]))) rfl (λj=>by dsimp only[a];grind [Ad])) (by simp only[U9,Vc,Vd];omega)};{obtain⟨bm,bo,aA⟩:=Fb (s:=false) w.d01 w.h0 w.h1 (λh=>ah (UH _ h)) (λh=>ah (UI _ h)) (q:=b) (v:=true) (k:=2) (λl hl=>⟨G,aS,ae l hl⟩);by_cases aN:b∈w.A;{have ay:B'.card=w.A.card:=by{dsimp only[B'];rw[Uq S];omega};obtain⟨b1,aE⟩:=Uu.mp (ay▸Uu.mpr ⟨b,aN⟩);have o:=UJ aE;have bc:=(Um.mp aE).1;have aW:t.2 b1=true:=w.tT b1 (UI _ o);have a7:c b1 Ui Ac:=by{simpa[aW]using w.hB b1 o};have an:t.2 b=true:=w.tT b (UH _ (UI _ aN));have a5:b1≠p:=λh=>Y (UI _ (h▸o));have aR:b≠b1:=λh=>V (h▸o);let e:=insert b1 (insert b a);have aH:U b1=false:=by{dsimp only[U];rw[Uv aR.symm,Ah (by simp[UA.mp w.d0B o,UA.mp w.d1B o])]};obtain⟨m4,aV,aK⟩:=LN aC a5 bc az ac aH aB as af a7;exact au e (w.A.erase b) (B'.erase b1) _ (UO _ _) ((UO _ _).trans (UO _ _)) (by rw[Uq aN,Uq aE,ay]) (by have:=w.d0A;have:=w.d0B;have:=w.d1A;have:=w.d1B;have:=w.dAB;dsimp only[e,a,B'];grind [Finset.disjoint_left]) (by ext j;dsimp only[e,a,B',c3a_WP.O];simp only[mem_union,mem_insert,mem_erase];grind) (Bg aA (BH aK rfl (λj=>by dsimp only[e,a,U];grind [Ad]))) (by have:w.S0.card+w.S1.card<=e.card:=UE w.d01▸UG λx hx=>mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hx));simp only[U9,aV];omega)};{have an:t.2 b=false:=by{have:=VC.mp w.hO b;grind};obtain⟨bp,ai⟩:=hch1';rw[an]at ai;obtain⟨s1,s2,ab⟩:=AK ai (by decide);have aU:∀aQ:VI n,H c (true,U) aQ (false,update (update U b false) b0 true)->aQ.length<=4->tr.length<=3*n := λaQ hm lm=>X _ (Bg aA (BH hm rfl (λj=>by dsimp only[a,U];grind [Ad]))) (by simp only[U9];omega);(cases s1<;>cases s2);{exact aU _ (by rw[update_comm m];exact Bg (A7 af ac) (A7 ab (by rw[Uv m];simp[U]))) (by simp)};{exact Vx ab aO};{obtain⟨m4,aV,aK⟩:=LN g aC m.symm az (by simp[U]) ac aB as ab af;exact aU m4 aK (by omega)};{exact aU _ (Bg (A7 ab (l:=U) (by simp[U])) (A7 af (by rw[Uv m.symm,ac]))) (by simp)}}}});cases l1;{cases U;{exact av (by simpa using A7 z (l:=D) rfl) (by simp)};{by_cases g:b=p;exact Vx ⟨g▸z,R.1⟩ a1;{exact ax g (λl hl=>A7 z hl) (by simp) (λV=>(ar b V).2.2 (by simpa[w.tT b (UI _ V)]using z)) (λh=>aL b g ⟨z,h⟩) aw}}};{have aj:=aM (by simp);have aY:c b Ac Ui->tr.length<=3*n:=λh=>av (by simpa using Bg (A7 aj (l:=D) rfl) (A7 h (by simp))) (by simp);cases U;exact aY z;{by_cases aP:c b Ac Ui;exact aY aP;{exact ax (λh=>aP (h▸R.1)) (λl hl=>by simpa using Bg (A7 aj hl) (A7 z (by simp))) (by simp) (λV=>(ar b V).1 (by simpa[w.tT b (UI _ V)]using aj)) aP aw}}}}}}}
end
lemma Ec{n:ℕ}(O:5<=n){P:Z n}{v t:Uh n}{a:VI n}(c:An P v t a)(r:v.2=D){p:Fin n}{G:L}(q:AU (J a p) K G\/A3 (J a p) K G)(b:∀j≠p,¬Af (J a j) K){e S1 A B:Ub n}(o:Disjoint e S1)(m:Disjoint e A)(k:Disjoint e B)(h:Disjoint S1 A)(l:Disjoint S1 B)(g:Disjoint A B)(f:e∪S1∪A∪B=(univ.erase p).filter (λi=>decide (K≠t.2 i)))(x:∀i∈e,J a i Ab (K,t.2 i))(w:∀i∈S1,J a i Ui (Q,t.2 i))(R:∀i∈A,J a i Ab (Q,t.2 i))(z:∀i∈B,J a i Ui (K,t.2 i)/\¬J a i Ab (K,t.2 i)/\¬J a i Ui (Q,t.2 i)/\¬J a i Ab (Q,t.2 i))(s:A.card+2<=B.card\/(A.card+1<=B.card/\v.1=K/\¬Af (J a p) K)):a.length<=3*n:=GW O c r q b ⟨e,S1,A,B,o,m,k,h,l,g,f,x,w,R,λi y=>(z i y).1⟩ (λi y=>(z i y).2) s
lemma CU{n:ℕ}(X:5<=n){P:Z n}{O t:Uh n}{a:VI n}(c:An P O t a)(v:O.2=D){p:Fin n}{G:L}(s:AU (J a p) Q G\/A3 (J a p) Q G)(b:∀j≠p,¬Af (J a j) Q){e S1 A B:Ub n}(q:Disjoint e S1)(k:Disjoint e A)(m:Disjoint e B)(l:Disjoint S1 A)(o:Disjoint S1 B)(g:Disjoint A B)(f:e∪S1∪A∪B=(univ.erase p).filter (λi=>decide (K≠t.2 i)))(y:∀i∈e,J a i Ab (K,t.2 i))(x:∀i∈S1,J a i Ui (Q,t.2 i))(R:∀i∈A,J a i Ab (Q,t.2 i)/\¬J a i Ab (K,t.2 i)/\¬J a i Ui (Q,t.2 i)/\¬J a i Ui (K,t.2 i))(U:∀i∈B,J a i Ui (K,t.2 i))(r:B.card+2<=A.card):a.length<=3*n:=by{let w:c3a_WP (J a) (univ.erase p) (D) t.2:=⟨e,S1,A,B,q,k,m,l,o,g,f,y,x,λi z=>(R i z).1,U⟩;have S:(a.map AH).length<=3*n:=GW X (Ba c) v (s.elim (λh=>.inl (Jw.mpr h)) (λh=>.inr (Jx.mpr h))) (λj V h=>b j V (DM.mp h)) w.sw (c3a_SB.swA (λi z=>(R i z).2)) (.inl r);simpa using S}
section
variable {n : ℕ} {P : Z n} {s0 t : Uh n} {tr : VI n}
lemma IE(hn:5<=n)(hs:An P s0 t tr)(hz:s0.2=D){r i:Fin n}(X:r≠i)(Y:Af (J tr r) K){z:L}(aD:Ai (J tr i) Q z\/AU (J tr i) Q z):tr.length<=3*n:=by{classical let e:=J tr;let p0:VJ n e K:=⟨r,.alt1,Y⟩;let g:Ub n:=univ \ {r,i};(have ae:∀(k:VJ n e Q)(y sv:L)(o lv:Ua n)(v t3:VI n),k.tid=i->k.kind.activeBit=T z->H e s0 v (y,o)->H e (sv,lv) t3 t->o i=z->lv i=z->(∀j∈g,o j≠lv j->∃s1 s2,e j (s1,o j) (s2,lv j))->((v.length+t3.length<=6/\k.kind.cost=1)\/(v.length+t3.length<=5/\(v.length:ℤ)+(t3.length:ℤ)+2*(y.toNat:ℤ)-2*(sv.toNat:ℤ)<=3))->tr.length<=3*n:=λk y sv o lv v t3 f a V aB m x ap ak=>by{(have av:k.kind.isAlt=K:=by{cases hk:k.kind<;>rw[hk]at a<;>simp[PumpKind.activeBit,PumpKind.isAlt]at a ⊢});obtain⟨w⟩:=c3a_WP.part (P:=e) g o lv ap;have aw:r∉w.O:=by{rw[w.hOf];simp[g]};have aj:i∉w.O:=by{rw[w.hOf];simp[g]};have aK:w.O.card<=n-2:=(w.hOf▸UF g _).trans (le_of_eq (by simp only[g,card_sdiff_of_subset (UP _),card_univ,Vl,card_pair X]));obtain⟨k0,k1,t2,ai,_,S⟩:=w.run2 p0 k y sv aw (f▸aj) rfl (by simp[PumpSpec.ready,a,f,m]) (λh=>Vx (h.trans f) X);rw[k.afterFires_of_not_alt av]at ai;let G:=p0.afterFires k0 (Ad w.O lv o);have af:∀j≠r,G j=lv j:=λj ao=>by{dsimp only[G];rw[p0.afterFires_ne _ _ ao];by_cases an:j=i;{subst an;rw[Ah aj,m,x]};{have:=VC.mp w.hO j;simp only[g,mem_filter,mem_sdiff,mem_univ,mem_insert,mem_singleton,true_and,VG]at this;grind [Ad]}};obtain⟨tf,lf,ay⟩:∃tf:VI n,tf.length<=1+k.kind.cost/\H e (sv,G) tf (sv,lv):=by{by_cases aA:G r=lv r;{exact⟨[],Vk _,Vm rfl (funext λj=>by grind)⟩};{have hu:update G r (!G r)=lv:=funext λj=>if h:j=r then by{subst h;simp[(Bi aA).symm]} else by{simp[h,af j h]};obtain⟨f0,l0,R⟩:=C7 Y G;rw[hu]at R;cases sv;{obtain⟨f1,l1,U⟩:=ET k a (s:=(Q,lv)) rfl (f▸x);exact⟨f0++f1,by simp[l0,l1],Bg R U⟩};{obtain⟨f1,l1,U⟩:=ET k a (s:=(Q,G)) rfl (by dsimp only;rw[f,af i X.symm,x]);exact⟨f1++f0,by simp[l0,l1],Bg U R⟩}}};(have ax:k.kind.cost=1\/k.kind.cost=2:=by{cases hk:k.kind<;>rw[hk]at a<;>simp[PumpKind.activeBit,PumpKind.cost]at a ⊢});(have:y.toNat<=1:=by{cases y<;>simp});(have:sv.toNat<=1:=by{cases sv<;>simp});exact Hj hs (Bg (Cv V ai ay) aB) (by{simp only[U9];obtain⟨h6,as⟩|⟨h5,h3⟩:=ak;({rw[as]at S lf;obtain⟨h,_⟩|⟨h,_⟩|h:=S<;>omega});{obtain⟨h,_⟩|⟨h,_⟩|h:=S;({obtain hc|hc:=ax<;>rw[hc]at h lf<;>omega});omega;omega}})});obtain h1|aa:=aD;{obtain⟨r1,b,hm⟩:=Ki hs.1 (.inl h1);exact ae ⟨i,.pres1 z,h1⟩ r1.s b.s r1.l b.l r1.t (b.t.reverse.map AX) rfl rfl r1.vt (Bk b.vt) r1.lp b.lp (λj ag=>hm j (by grind)) (.inl ⟨by have:=r1.le;have:=b.le;simp;omega,rfl⟩)};{(obtain⟨y,o,v,V,m,aO,aQ,ah⟩:∃y o v,H e s0 v (y,o)/\o i=z/\v.length<=2/\(v.length:ℤ)+2*(y.toNat:ℤ)<=2/\(∀j∈g,o j=K):=by{rw[show s0=(s0.1,D) from Vm rfl hz];cases aq:z;({exact⟨s0.1,D,[],rfl,rfl,by simp,by cases s0.1<;>simp,λ_ _=>rfl⟩});{have A:e i Ui Ac:=by{simpa[aq]using aa.2};cases aG:s0.1;{exact⟨K,update (update (D) r Q) i Q,_,Bg (A7 Y.1 rfl) (A7 A (by grind)),by simp,by simp,by simp,by grind⟩};{exact⟨K,update (D) i Q,_,A7 A rfl,by simp,by simp,by simp,by grind⟩}}});obtain⟨b⟩:=I4 hs.1 hz aa.1;(have aM:(b.t3.length:ℤ)-2*(b.sv.toNat:ℤ)<=1:=b.sv_eq.elim (λ⟨h1,_⟩=>by rw[h1];cases b.sv<;>simp) (λh1=>by rw[h1];have:=b.le;simp;omega));exact ae ⟨i,.pres2A z,aa⟩ y b.sv o b.lv v b.t3 rfl rfl V b.vt m b.lp (λj ag hne'=>by{rw[ah j ag]at hne' ⊢;by_cases ad:T j=b.q;{obtain⟨c,hc⟩:=(b.hq j ad.symm).2.2.1;exact AK hc hne'};{rw[b.nq j (by grind) ad]at hne' ⊢;have h:=AM (Ap hs.1) j;rw[hz]at h;exact AK h hne'}}) (.inr ⟨by have:=b.le;omega,by omega⟩)}}
end
lemma Dg{n:ℕ}(j:5<=n){P:Z n}{m t:Uh n}{f:VI n}(a:An P m t f)(c:m.2=D){l k:Fin n}(e:l≠k)(b:Af (J f l) K){r:L}(i:Ak (J f k) Q r):f.length<=3*n:=by{obtain q|h|g:=i;exact IE j a c e b (.inl q);exact IE j a c e b (.inr h);{have o:(Cw t f).length<=3*n:=IE j (Hk a c) rfl e (Gn.mpr b) (.inr (HQ.mpr g));rwa[H4]at o}}
lemma Fm{n:ℕ}(k:5<=n){P:Z n}{i t:Uh n}{c:VI n}(a:An P i t c)(g:i.2=D){j h:Fin n}(e:j≠h){m:L}(f:Ak (J c j) K m)(b:Af (J c h) Q):c.length<=3*n:=by{have l:(c.map AH).length<=3*n:=Dg k (Ba a) g e.symm (DM.mpr b) (Fj.mpr f);simpa using l}
lemma Dh{n:ℕ}(hn:5<=n){P:Z n}{s0 t:Uh n}{m:VI n}(a:An P s0 t m)(ao:s0.1=false)(f:s0.2=λ_=>false){p:Fin n}{a1:L}(y:Ai (J m p) true a1)(k:∀j≠p,¬Af (J m j) true)(G:AO (J m p) false\/t.1=false\/¬Af (J m p) true){S0 S1 A B:Ub n}(ad:Disjoint S0 S1)(U:Disjoint S0 A)(ac:Disjoint S0 B)(V:Disjoint S1 A)(Y:Disjoint S1 B)(S:Disjoint A B)(R:S0∪S1∪A∪B=(univ.erase p).filter (λi=>decide (false≠t.2 i)))(ak:∀i∈S0,J m i Ab (false,t.2 i))(aj:∀i∈S1,J m i Ui (true,t.2 i))(hA:∀i∈A,J m i Ab (true,t.2 i)/\¬J m i Ab (false,t.2 i)/\¬J m i Ui (true,t.2 i)/\¬J m i Ui (false,t.2 i))(hB:∀i∈B,J m i Ui (false,t.2 i))(ah:B.card+2<=A.card):m.length<=3*n:=by{classical let x:=J m;let w:c3a_WP x (univ.erase p) (λ_=>false) t.2:=⟨S0,S1,A,B,ad,U,ac,V,Y,S,R,ak,aj,λi hi=>(hA i hi).1,hB⟩;by_cases as:B.card+3<=A.card;{have hl:(m.map AH).length<=3*n:=GV hn (Ba a) f (Jv.mpr y) w.sw (c3a_SB.swA (λi hi=>(hA i hi).2)) (.inl as);simpa using hl};cases ai:t.1;{have hl:(Cw (AL t) (m.map AH)).length<=3*n:=GV hn (Hk (Ba a) f) rfl (Ll.mpr (Jv.mpr y)) (w.sw.rx1 (t:=AL t)) ((c3a_SB.swA (λi hi=>(hA i hi).2)).rx1 (t:=AL t)) (.inr ⟨ah,by simp[AL,ai],λj hj h=>k j hj (DM.mp (Gn.mp h))⟩);simpa[H4]using hl};{obtain⟨b,o,w',_,BD,_,an,eA,eB,_,pB⟩:=Kj a.1 f (.inl y) w;let r:=b.q.toFinset∪o.q.toFinset;have⟨ap,aG⟩:=Kk b o f A BD (λi hi=>w.tT i (by simp[w,hi])) an pB;have⟨ax,aq⟩:=H5 eB eA;dsimp only[w,r]at ax aq;let p1:VJ n x true:=⟨p,.pres1 a1,y⟩;have hpO':p∉w'.O:=by{rw[w'.hOf];simp};have az:=w'.ov (b.lp.trans o.lp.symm);have aD:=w'.cL;have aL:=w'.cS;have aY:=b.le;have aX:=o.le;have aa:=Bk o.vt;by_cases aw:w'.B.card+1<=w'.A.card;({obtain⟨t2,l2,ab⟩:=w'.run10 p1 b.s o.s hpO' aw (by simp[p1,PumpSpec.ready,PumpKind.activeBit,b.lp]);(rw[p1.afterFires_of_not_alt rfl,az]at ab;have hc:p1.kind.cost=1:=rfl;have:b.s.toNat<=1:=by{cases b.s<;>simp});exact Hj a (Cv b.vt ab aa) (by dsimp only[c3a_WP.O]at aD aL;simp only[U9,List.length_map,List.length_reverse,l2,hc];omega)});{have aF:w'.A.card=w'.B.card:=by{omega};(have af:∀h:b.q=Uj\/o.q=Uj,False:=λh=>by{(have aK:r.card<=1:=h.elim (λh0=>by cases h3:o.q<;>simp[r,h0,h3]) (λh0=>by cases h1:b.q<;>simp[r,h0,h1]));have:(A∩r).card+BD.card<=1:=by{rw[<-UE (ap (.inr h))];exact(UG (union_subset inter_subset_right an)).trans aK};dsimp only[r]at this;omega});obtain⟨q1,h1c'⟩:=Option.ne_none_iff_exists'.mp (λh=>af (.inl h));obtain⟨q3,h3c'⟩:=Option.ne_none_iff_exists'.mp (λh=>af (.inr h));have X:a1=true:=by{cases ha:a1 with|true=>rfl | false=>obtain⟨_,_,_,hq⟩:=b.z (by rw[f,ha]);rw[h1c']at hq;cases hq};have ar:t.2 p=false:=by{cases ht:t.2 p with|false=>rfl | true=>obtain⟨_,_,_,hq⟩:=o.z (by rw[ht,X]);rw[h3c']at hq;cases hq};have e:x p Ui (b.s,true):=by{simpa[ao,f,X]using(b.hq q1 h1c').2.2.2};have g:x p (o.s,true) Ab:=by{simpa[ai,X,ar,Aq]using(o.hq q3 h3c').2.2.2};have ag:AU (x p) true false\/A3 (x p) true false->m.length<=3*n:=λh => CU hn a f h k ad U ac V Y S R ak aj hA hB ah;(cases aA:b.s<;>cases ay:o.s<;>rw[aA]at e<;>rw[ay]at g);exact ag (.inr ⟨e,g⟩);{exact G.elim (λaE=>Df hn a f ⟨e,g⟩ aE (.inr ⟨a1,.inl y⟩) ad U ac V Y S R ak aj (λi hi=>(hA i hi).1) hB (.inl ah)) (λh=>h.elim (by simp[ai]) (λaI=>Vx ⟨e,g⟩ aI))};{obtain⟨t2,l2,ab⟩:=w'.ebwF1 true hpO' (v:=b.l p) (c:=1) (λl hl=>⟨_,le_rfl,BH (A7 y (hl.trans b.lp)) rfl (λj=>by have:=hl.trans b.lp;grind)⟩) aF;rw[show update (Ad w'.O o.l b.l) p (b.l p)=o.l by rw[az,b.lp.trans o.lp.symm,update_eq_self]]at ab;exact Hj a (Cv b.vt (by rw[aA,ay];exact ab) aa) (by simp only[U9,List.length_map,List.length_reverse];omega)};exact ag (.inl ⟨e,g⟩)}}}
lemma EN{n:ℕ}(Y:5<=n){P:Z n}{z t:Uh n}{a:VI n}(c:An P z t a)(f:z.1=K)(y:z.2=D)(s:t.1=K){p:Fin n}{S:L}(x:AU (J a p) Q S\/A3 (J a p) Q S)(b:∀j,¬Af (J a j) Q){e S1 A B:Ub n}(r:Disjoint e S1)(l:Disjoint e A)(o:Disjoint e B)(m:Disjoint S1 A)(q:Disjoint S1 B)(k:Disjoint A B)(g:e∪S1∪A∪B=(univ.erase p).filter (λi=>decide (K≠t.2 i)))(O:∀i∈e,J a i Ab (K,t.2 i))(G:∀i∈S1,J a i Ui (Q,t.2 i))(U:∀i∈A,J a i Ab (Q,t.2 i)/\¬J a i Ab (K,t.2 i)/\¬J a i Ui (Q,t.2 i)/\¬J a i Ui (K,t.2 i))(X:∀i∈B,J a i Ui (K,t.2 i))(v:B.card+1<=A.card):a.length<=3*n:=by{let _:=f;let w:c3a_WP (J a) (univ.erase p) (D) t.2:=⟨e,S1,A,B,r,l,o,m,q,k,g,O,G,λi R=>(U i R).1,X⟩;have hno':∀j,¬Af (J (Cw (AL t) (a.map AH)) j) K:=λj h=>b j (DM.mp (Gn.mp h));have V:(Cw (AL t) (a.map AH)).length<=3*n:=GW Y (Hk (Ba c) y) rfl (x.elim (λh=>.inr (Lm.mpr (Jw.mpr h))) (λh=>.inl (HQ.mpr (Jx.mpr h)))) (λj _=>hno' j) (w.sw.rx1 (t:=AL t)) ((c3a_SB.swA (λi R=>(U i R).2)).rx1 (t:=AL t)) (.inr ⟨v,by simp[AL,s],hno' p⟩);simpa[H4]using V}
section
variable {n : ℕ} {P : Z n} {s0 t : Uh n} {tr : VI n}
lemma FF{j:Fin n}(g:H P s0 tr t){k l:L}(e:J tr j (k,K) (l,Q))(b:t.2 j=K):∃x y,J tr j (x,Q) (y,K):=by{obtain⟨m,o,i,_,q⟩:=e;obtain⟨r,s,rfl⟩:=Va o;obtain⟨u,_,_,_,_,f⟩:=Ax.mp g;have c:(Ag u m).2 j=Q:=by{simp[Ag,i,show m.l2=Q from Vw Prod.snd q]};obtain⟨x,y,a⟩:=AV f (by rw[c,b];decide);rw[c,b]at a;exact⟨x,y,Au (λ_ h=>by simp[h]) j _ _ a⟩}
lemma Lo{j:Fin n}{U V l i:L}(ab:(U,V)≠(l,i))(O:H P s0 tr t)(X:J tr j (U,K) (V,Q))(h2:J tr j (l,K) (i,Q)):∃x y,J tr j (x,Q) (y,K):=by{obtain⟨m1,m,b,e,q⟩:=X;obtain⟨m2,A,c,f,r⟩:=h2;have k:m1≠m2:=λY=>by{subst Y;grind};obtain⟨p1,p2,rfl⟩:=Va m;obtain⟨u1,G,o,g,w,s⟩:=Ax.mp O;obtain R|z:=U8.mp A;{obtain⟨x,y,a⟩:=FF G ⟨m2,R,c,f,r⟩ (by rw[<-b,g];exact Vw Prod.snd e);exact⟨x,y,Au (λ_ h=>by simp[h]) j _ _ a⟩};{obtain⟨q1,q2,rfl⟩:=Va ((U7.mp z).elim (λh=>Vx h.symm k) id);obtain⟨u2,S,_,v,_,_⟩:=Ax.mp s;obtain⟨x,y,a⟩:=FF (tr:=m1::q1) ⟨o,g,w,S⟩ ⟨m1,U6,b,e,q⟩ (by rw[<-c,v];exact Vw Prod.snd f);exact⟨x,y,Au (λ_ h=>by obtain rfl | h:=U7.mp h;simp;simp[h]) j _ _ a⟩}}
lemma Km(o:An P s0 t tr){j:Fin n}(G:¬AO (J tr j) false)(z:¬AO (J tr j) true)(q:J tr j Ab Aa):(∀u v,J tr j u v->(u=Ab/\v=Aa)\/(u=Aa/\v=Ab))/\(¬J tr j Aa Ab->t.2 j=true):=by{simp only[AO,Ak,Ai,AU,A3,Af,not_or,not_exists,not_and,Bool.forall_bool,UX,UW]at G z;(have f:∀x y,J tr j (x,true) (y,false)->x=true/\y=false:=λx y h=>by{cases x<;>cases y<;>grind});refine⟨λ⟨k,w⟩ ⟨i,r⟩ c=>?_,λl=>by cases s:t.2 j with|true=>rfl | false=>obtain⟨x,y,e⟩:=FF o.1 q s;obtain⟨rfl,rfl⟩:=f x y e;exact Vx e l⟩;have g:∀u,¬J tr j u u:=λu ⟨m,A,_,a,b⟩=>BP o A (a.trans b.symm);(cases w<;>cases r);({cases k<;>cases i<;>first|exact Vx c (g _)|grind});({cases k<;>cases i<;>[skip;exact .inl ⟨rfl,rfl⟩;skip;skip]<;>(obtain⟨x,y,e⟩:=Lo (by decide) o.1 q c;obtain⟨rfl,rfl⟩:=f x y e;grind)});{obtain⟨rfl,rfl⟩:=f k i c;exact .inr ⟨rfl,rfl⟩};{cases k<;>cases i<;>first|exact Vx c (g _)|grind}}
end
lemma GI{n:ℕ}{P:Z n}{A t:Uh n}{b:VI n}(a:An P A t b){j:Fin n}(m:A.2 j=K)(c:¬AO (J b j) K)(e:¬AO (J b j) Q):(∀u v,J b j u v->u.1=v.1)\/(J b j Ab Aa/\(∀u v,J b j u v->(u=Ab/\v=Aa)\/(u=Aa/\v=Ab))/\(¬J b j Aa Ab->t.2 j=Q))\/(J b j Ui Ac/\(∀u v,J b j u v->(u=Ui/\v=Ac)\/(u=Ac/\v=Ui))/\(¬J b j Ac Ui->t.2 j=Q)):=by{by_cases g:J b j Ab Aa;exact .inr (.inl ⟨g,Km a c e g⟩);{by_cases f:J b j Ui Ac;({have⟨k,l⟩:=Km (Ba a) (j:=j) (λh=>e (ID.mp h)) (λh=>c (ID.mp h)) (F6.mpr f);refine .inr (.inr ⟨f,λ⟨s,q⟩ ⟨r,o⟩ i=>?_,λw=>l λh=>w (F6.mp h)⟩);have h':=k (!s,q) (!r,o) (F6.mpr (by simpa using i));cases s<;>cases q<;>cases r<;>cases o<;>simp at h' ⊢});{simp only[AO,Ak,Ai,AU,A3,Af,not_or,not_exists,not_and,Bool.forall_bool,UX,UW]at c e;refine .inl λ⟨s,q⟩ ⟨r,o⟩ i=>?_;(cases s<;>cases r<;>try rfl);(all_goals cases q<;>cases o<;>try grind);all_goals obtain⟨x,y,z⟩:=FF (Bk a.1) (by rw[DW];exact i) m;rw[DW]at z;cases x<;>cases y<;>grind [Aq]}}}
section c1_Strip
open List
open Nat (testBit)
abbrev FG:=L×L->L×L->Prop
inductive c1_E | p (s l : L) | u | d
abbrev Cx:=L×L×ℤ
def Bp(s:Cx):c1_E->Cx | .p a b=>(a,b,s.2.2) | .u=>(Q,s.2.1,s.2.2+1) | .d=>(K,s.2.1,s.2.2-1)
def Ku(c:FG)(s:Cx):c1_E->Prop | .p a b=>c (s.1,s.2.1) (a,b) | .u=>s.1=K | .d=>s.1=Q
def AY(a:FG):Cx->Ud c1_E->Cx->Prop
 | s,[],t=>s=t | s,x::xs,t=>Ku a s x/\AY a (Bp s x) xs t
def AW(s:Cx):Ud c1_E->Ud Cx | []=>[s] | x::xs=>s::AW (Bp s x) xs
abbrev DF(s:Cx)(w:Ud c1_E):=∃v∈AW s w,v.1=true
def Bh(q:ℤ):Ud c1_E->Ud (L×ℤ)
 | []=>[] | .p _ _::xs=>Bh q xs | .u::xs=>(Q,q+1)::Bh (q+1) xs | .d::xs=>(K,q-1)::Bh (q-1) xs
def Dw(a b:ℤ):ℤ×ℤ->Ud (L×ℤ)->ℤ×ℤ
 | ab,[]=>ab | ab,(true,q')::xs=>Dw a b (max ab.1 (ab.2+q'-a),ab.2) xs | ab,(false,q')::xs=>Dw a b (ab.1,max ab.2 (ab.1-q'-b)) xs
abbrev Br(pA pB q:ℤ)(ab:ℤ×ℤ)(w:Ud c1_E):=Dw pA pB ab (Bh q w)
inductive c1_SD : Ud (L × ℤ) → Ud (L × ℤ) → Prop
 | nil (s):c1_SD [] s|skip {s1 s2} (x):c1_SD s1 s2->c1_SD s1 (x::s2)
 | plus {q1 q2 s1 s2}:q1<=q2->c1_SD s1 s2->c1_SD ((true,q1)::s1) ((true,q2)::s2)
 | minus {q1 q2 s1 s2}:q2<=q1->c1_SD s1 s2->c1_SD ((false,q1)::s1) ((false,q2)::s2)
abbrev Go(G:FG)(t1 tp:L)(R:ℤ)(w0:Ud c1_E):=∃w,w.length<=11/\AY G (false,false,0) w (t1,tp,R)/\c1_SD (Bh 0 w) (Bh 0 w0)/\DF (false,false,0) w
abbrev Kv(G:FG)(s t:Cx)(pA pB aC bC:ℤ)(V:Ud c1_E->Prop)(w:Ud c1_E):=(Br pA pB s.2.2 (0,0) w).1<=aC/\(Br pA pB s.2.2 (0,0) w).2<=bC/\∀w',AY G s w' t->(Br pA pB s.2.2 (0,0) w').1<=aC->(Br pA pB s.2.2 (0,0) w').2<=bC->V w'->w.length<=w'.length
lemma Jl(s:Cx)(w:Ud c1_E):AW s w≠[]:=by cases w<;>simp[AW]
lemma MF(s:Cx):∀w,(AW s w).length=w.length+1
 | []=>rfl | x::xs=>by simp[AW,MF (Bp s x) xs]
@[local simp] lemma Di(s:Cx)(w:Ud c1_E):s∈AW s w:=by cases w<;>simp[AW]
lemma H7{c b:ℤ}{w:Ud c1_E}(h:Bh c w=[]):Bh b w=[]:=by{induction w with|nil=>rfl | cons x _ a=>cases x<;>simp[Bh]at h ⊢;exact a h}
lemma JA(a b:ℤ)(c:ℤ×ℤ):∀s1 s2,Dw a b c (s1++s2)=Dw a b (Dw a b c s1) s2
 | [],_=>rfl | (true,_)::xs,s2=>JA a b _ xs s2 | (false,_)::xs,s2=>JA a b _ xs s2
lemma Kw(f g:ℤ){s1 s2}(h:c1_SD s1 s2):∀{a1 a2 b1 b2:ℤ},a1<=a2->b1<=b2 ->
 (Dw f g (a1,b1) s1).1<=(Dw f g (a2,b2) s2).1/\(Dw f g (a1,b1) s1).2<=(Dw f g (a2,b2) s2).2:=by
 induction h with
 | nil s=>intro _ a2 _ b2 a c;induction s generalizing a2 b2 with
  | nil=>exact⟨a,c⟩ | cons x _ e=>obtain⟨b,_⟩:=x;cases b<;>[exact e a (c.trans (le_max_left _ _));exact e (a.trans (le_max_left _ _)) c]
 | skip x _ e=>intro _ _ _ _ a c;obtain⟨b,_⟩:=x;cases b<;>[exact e a (c.trans (le_max_left _ _));exact e (a.trans (le_max_left _ _)) c]
 | plus _ _ e=>intro _ _ _ _ a c;exact e (max_le_max a (by omega)) c
 | minus _ _ e=>intro _ _ _ _ a c;exact e a (max_le_max c (by omega))
lemma Kx(b c q:ℤ)(a:ℤ×ℤ)(w:Ud c1_E):a.1<=(Br b c q a w).1/\a.2<=(Br b c q a w).2:=Kw b c (.nil _) le_rfl le_rfl
lemma EC:∀{a b c d:Ud (L×ℤ)},c1_SD a b->c1_SD c d->c1_SD (a++c) (b++d)
 | _,[],_,_,.nil _,h=>h | _,x::_,_,_,.nil _,h=>.skip x (EC (.nil _) h)
 | _,_,_,_,.skip x h1,h=>.skip x (EC h1 h) | _,_,_,_,.plus p h1,h=>.plus p (EC h1 h) | _,_,_,_,.minus p h1,h=>.minus p (EC h1 h)
lemma Hl:∀{a b:Ud (L×ℤ)},Sublist a b->c1_SD a b
 | _,_,.slnil=>.nil _ | _,_,.cons x h=>.skip x (Hl h)
 | _,_,.cons_cons (true,_) h=>.plus le_rfl (Hl h) | _,_,.cons_cons (false,_) h=>.minus le_rfl (Hl h)
lemma Hm:∀{a b c:Ud (L×ℤ)},c1_SD a b->c1_SD b c->c1_SD a c
 | _,_,_,h,.skip x h2=>.skip x (Hm h h2) | _,_,_,.nil _,_=>.nil _
 | _,_,_,.skip _ h1,.plus _ h2=>.skip _ (Hm h1 h2) | _,_,_,.skip _ h1,.minus _ h2=>.skip _ (Hm h1 h2)
 | _,_,_,.plus p1 h1,.plus p2 h2=>.plus (p1.trans p2) (Hm h1 h2) | _,_,_,.minus p1 h1,.minus p2 h2=>.minus (p2.trans p1) (Hm h1 h2)
section c1_S1
variable {G : FG} {s t u v : Cx} {w w1 w2 : Ud c1_E}
lemma Hn{l:L}{q:ℤ}:AY G (K,l,q) [.u] (Q,l,q+1):=⟨rfl,rfl⟩
lemma H8{l:L}{q:ℤ}:AY G (Q,l,q+1) [.d] (K,l,q):=⟨rfl,by simp[AY,Bp]⟩
lemma Cl(a:AY G s w1 u)(c:AY G u w2 t):AY G s (w1++w2) t:=by{induction w1 generalizing s with|nil=>exact a▸c | cons _ _ b=>exact⟨a.1,b a.2⟩}
lemma IF(h:AY G s w t):t∈AW s w:=by{induction w generalizing s with|nil=>exact h▸Di _ _ | cons _ _ a=>exact mem_cons_of_mem _ (a h.2)}
lemma BQ(a:AY G s w1 u):v∈AW s (w1++w2)↔v∈AW s w1\/v∈AW u w2:=by{induction w1 generalizing s with|nil=>subst a;simp[AW];exact λh=>h▸Di _ _ | cons _ _ b=>simp only[cons_append,AW,U7,b a.2];tauto}
lemma Fn{P:Cx->Prop}(b:AY G s w1 u)(h:∀v∈AW s (w1++w2),P v):(∀v∈AW s w1,P v)/\(∀v∈AW u w2,P v):=⟨λv a=>h v ((BQ b).mpr (Uf a)),λv a=>h v ((BQ b).mpr (Ae a))⟩
lemma Ky(h:AY G s w t)(c:u∈AW s w)(b:u≠t):u∈(AW s w).dropLast:=by{have a:∀{s t:Cx}{w},AY G s w t->(AW s w).getLast (Jl s w)=t:=λ{s t w} h=>by{induction w generalizing s with|nil=>exact h | cons _ _ e=>simpa[AW,getLast_cons (Jl _ _)]using e h.2};rw[<-dropLast_append_getLast (Jl s w),mem_append,List.mem_singleton,a h]at c;exact c.resolve_right b}
lemma Ho(P:Cx->Prop)[DecidablePred P](h:AY G s w t)(e:∃v∈AW s w,P v):∃w1 w2 v,w=w1++w2/\AY G s w1 v/\AY G v w2 t/\P v/\∀u∈(AW s w1).dropLast,¬P u:=by{induction w generalizing s with| nil=>{obtain⟨v,g,f⟩:=e;simp[AW]at g;subst g;exact⟨[],[],v,rfl,rfl,h,f,by simp[AW]⟩} | cons x _ k=>{by_cases c:P s;{exact⟨[],_,s,rfl,rfl,h,c,by simp[AW]⟩};obtain⟨v,g,f⟩:=e;obtain⟨a,b,v',rfl,n,l,i,m⟩:=k h.2 ⟨v,(mem_cons.mp g).resolve_left (λo=>c (o▸f)),f⟩;exact⟨x::a,b,v',rfl,⟨h.1,n⟩,l,i,λu j=>by rw[AW,dropLast_cons_of_ne_nil (Jl _ _)]at j;exact(mem_cons.mp j).elim (·▸c) (m u)⟩}}
lemma Jm(h:AY G s w t)(g:v∈AW s w):∃w1 w2,w=w1++w2/\AY G s w1 v/\AY G v w2 t:=by{classical obtain⟨a,b,_,c,e,f,rfl,_⟩:=Ho (·=v) h ⟨v,g,rfl⟩;exact⟨a,b,c,e,f⟩}
lemma MR(h:AY G s w t)(e:¬(AW s w).Nodup):∃w1 w2 w3 v,w=w1++w2++w3/\w2≠[]/\AY G s w1 v/\AY G v w2 v/\AY G v w3 t:=by{induction w generalizing s with| nil=>{exact Vx (nodup_singleton s) e} | cons x k j=>{simp only[AW,nodup_cons]at e;push Not at e;by_cases i:s∈AW (Bp s x) k;{obtain⟨a,b,rfl,f,g⟩:=Jm h.2 i;exact⟨[],x::a,b,s,rfl,cons_ne_nil _ _,rfl,⟨h.1,f⟩,g⟩};{obtain⟨a,b,c,v,rfl,l,f,g,m⟩:=j h.2 (e i);exact⟨x::a,b,c,v,rfl,l,⟨h.1,f⟩,g,m⟩}}}
lemma Kz(d:ℤ)(h:AY G s w t):AY G (s.1,s.2.1,s.2.2+d) w (t.1,t.2.1,t.2.2+d):=by{induction w generalizing s with|nil=>exact h▸rfl | cons x _ a =>{exact⟨by cases x<;>exact h.1,by rw[show Bp (s.1,s.2.1,s.2.2+d) x=((Bp s x).1,(Bp s x).2.1,(Bp s x).2.2+d)by cases x<;>simp[Bp]<;>omega];exact a h.2⟩}}
lemma B6(a:AY G s w1 u):Bh s.2.2 (w1++w2)=Bh s.2.2 w1++Bh u.2.2 w2:=by{induction w1 generalizing s with|nil=>exact a▸rfl | cons x _ b=>have:=b a.2;cases x<;>simp only[Bp]at this<;>simp only[cons_append,Bh,this]}
lemma Lp(h:AY G s w t)(c:∀v∈AW s w,v.2.2=s.2.2):Bh s.2.2 w=[]:=by{induction w generalizing s with|nil=>rfl | cons x _ e =>{have g:(Bp s x).2.2=s.2.2:=c _ (mem_cons_of_mem _ (Di _ _));cases x with|p a b=>exact e (s:=Bp s (.p a b)) h.2 λv f=>c v (mem_cons_of_mem _ f) | u | d=>simp[Bp]at g}}
lemma HS(e:L)(k:ℤ)(f:AY G s w t)(g:if e then s.2.2<k else k<s.2.2)(q:if e then k<=t.2.2 else t.2.2<=k):∃w1 w2 l,w=w1++(if e then c1_E.u else .d)::w2/\AY G s w1 (!e,l,if e then k-1 else k+1)/\AY G (e,l,k) w2 t/\∀v∈AW s w1,if e then v.2.2<k else k<v.2.2:=by{induction w generalizing s with|nil=>subst f;cases e<;>simp at g q<;>omega | cons x i h =>{by_cases c:(Bp s x).2.2=k;({(cases e<;>cases x<;>simp only[Bp,↓reduceIte,UV,UX,UW]at g c ⊢<;>try omega);all_goals exact⟨[],i,s.2.1,rfl,Vm f.1 (Vm rfl (by dsimp only;omega)),by simpa[Bp,c]using f.2,by simpa[AW]using g⟩});{(obtain⟨a,b,l,rfl,n,j,m⟩:=h f.2 (by cases e<;>cases x<;>simp[Bp]at g c ⊢<;>omega));exact⟨x::a,b,l,rfl,⟨f.1,n⟩,j,λv o=>(mem_cons.mp o).elim (·▸g) (m v)⟩}}}
lemma LO(c:L)(k:ℤ)(z:AY G s w t)(A:if c then s.2.2<k else k<s.2.2)(R:if c then k<=t.2.2 else t.2.2<=k):∃w1 w2 l,w=w1++(if c then c1_E.u else .d)::w2/\AY G s w1 (!c,l,if c then k-1 else k+1)/\AY G (c,l,k) w2 t/\∀v∈AW (c,l,k) w2,if c then k<=v.2.2 else v.2.2<=k:=by{generalize hn:w.length=n;induction n using Nat.strong_induction_on generalizing s w with|h n ih =>{obtain⟨a,b,l,rfl,r,q,_⟩:=HS c k z A R;by_cases e:∃v∈AW (c,l,k) b,if c then v.2.2<k else k<v.2.2;({obtain⟨v,o,hv'⟩:=e;obtain⟨P,x,rfl,f,g⟩:=Jm q o;obtain⟨O,y,l',rfl,i,j,m⟩:=ih x.length (by simp at hn;omega) g hv' rfl;exact⟨a++(if c then .u else .d)::(P++O),y,l',by simp[append_assoc],Cl r ⟨by cases c<;>rfl,by cases c<;>simpa[Bp]using Cl f i⟩,j,m⟩});{push Not at e;exact⟨a,b,l,rfl,r,q,λv o=>by have:=e v o;cases c<;>simp at this ⊢<;>omega⟩}}}
lemma KT{k l x o:ℤ}{g:Ud c1_E->Prop}{m m' h:Ud c1_E}(a:Kv G s t k l x o g w)(c:w=w1++m++h)(q:m'.length < m.length)(e:AY G s w1 u)(r:AY G u m v)(f:AY G u m' v)(y:AY G v h t)(n:c1_SD (Bh u.2.2 m') (Bh u.2.2 m))(j:g (w1++m'++h)):False:=by{have i:c1_SD (Bh s.2.2 (w1++m'++h)) (Bh s.2.2 w):=by{rw[c,B6 (Cl e f),B6 e,B6 (Cl e r),B6 e];exact EC (EC (Hl (Sublist.refl _)) n) (Hl (Sublist.refl _))};have b:=Kw k l i (a1:=0) (a2:=0) (b1:=0) (b2:=0) le_rfl le_rfl;have:=a.2.2 _ (Cl (Cl e f) y) (b.1.trans a.1) (b.2.trans a.2.1) j;rw[c]at this;simp at this;omega}
lemma H9{h l k n:ℤ}{a:Ud c1_E->Prop}{m b:Ud c1_E}(g:Kv G s t h l k n a w)
 (f:w=w1++m++b) (c:m≠[]) (i:AY G s w1 u) (j:AY G u m u) (o:AY G u b t) (e:a (w1++b)):False :=
 KT (m':=[]) g f (by simp[length_pos_of_ne_nil c]) i j rfl o (.nil _) (by simpa using e)
lemma LP{s0 t1 tp vis:L}{ao pA pB aC bC:ℤ}{need1:L}(hw:AY G (s0,false,0) w (t1,tp,ao))(aB:Kv G (s0,false,0) (t1,tp,ao) pA pB aC bC (λw'=>need1=true->∃v∈AW (s0,false,0) w',v.1=vis) w):∀v∈AW (s0,false,0) w,v.2.2<=max 0 ao+1:=by{classical obtain⟨vM,aP,aj⟩:=(AW (s0,false,0) w).toFinset.exists_max_image (·.2.2) ⟨_,mem_toFinset.mpr (Di _ _)⟩;simp only[mem_toFinset]at aP aj;suffices hMb:vM.2.2<=max 0 ao+1 from λv U=>(aj v U).trans hMb;by_contra hgt;push Not at hgt;let q:=vM.2.2-2;let e:=@Cl G;obtain⟨a8,bf,rfl,h1,h2⟩:=Jm hw aP;have⟨ax,au⟩:=Fn h1 aj;obtain⟨wa,wb',A,rfl,r,hwb',aa⟩:=LO true (q+1) h1 (by simp;omega) (by simp;omega);obtain⟨wc',wd,R,rfl,hwc',aE,X⟩:=HS false q h2 (by simp;omega) (by simp;omega);simp only[↓reduceIte,UV,UW,UX,show q+1-1=q by omega]at r hwb' aa hwc' aE X ax au hw aB;have⟨_,ay⟩:=Fn r ax;have⟨aD,_⟩:=Fn hwc' au;let E':=wb'++wc';let j:=[.u]++E'++[.d];have hE':AY G (true,A,q+1) E' (true,R,q+1):=e hwb' hwc';have hE:AY G (false,A,q) j (false,R,q):=e (e Hn hE') H8;have ak:(wa++c1_E.u::wb')++(wc'++c1_E.d::wd)=wa++j++wd:=by{simp[j,E',append_assoc]};have g:∀v∈AW (true,A,q+1) E',q+1<=v.2.2/\v.2.2<=q+2:=λv U=>by{obtain am|aI:=(BQ hwb').mp U;{exact⟨aa v am,by have:=ay v (mem_cons_of_mem _ am);omega⟩};{exact⟨by have:=X v aI;omega,by have:=aD v aI;omega⟩}};have y:∀{m'},AY G (false,A,q) m' (false,R,q)->DF (false,A,q) m'->need1=true->∃z∈AW (s0,false,0) (wa++m'++wd),z.1=vis:=λhm' am _=>by{cases vis;exact⟨(false,A,q),(BQ (e r hm')).mpr (Uf ((BQ r).mpr (Uf (IF r)))),rfl⟩;{obtain⟨z,hz,a0⟩:=am;exact⟨z,(BQ (e r hm')).mpr (Uf ((BQ r).mpr (Ae hz))),a0⟩}};have P:∀m':Ud c1_E,m'.length<j.length->AY G (false,A,q) m' (false,R,q)->c1_SD (Bh q m') (Bh q j)->DF (false,A,q) m'->False := λm' hl hm hd U=>KT aB ak hl r hE hm aE hd (y hm U);have aw:c1_SD [(true,q+1),(false,q)] (Bh q j):=by{rw[show j=[.u]++E'++[.d] from rfl,B6 (e Hn hE')];simp only[Bh,cons_append,nil_append];exact .plus le_rfl (EC (.nil _) (.minus (by omega) (.nil _)))};have n:∀{a b c:Ud c1_E}{z:Cx},E'=a++b++c->b≠[]->AY G (true,A,q+1) a z->AY G z b z->AY G z c (true,R,q+1)->False:=λ{a b c _} aV aO ha hb hc=>H9 aB (by rw[ak,show j=[.u]++E'++[.d] from rfl,aV];simp[append_assoc]) aO (e (e r Hn) ha) hb (e (e hc H8) aE) λhn=>by{simpa[append_assoc]using y (m':=[.u]++(a++c)++[.d]) (e (e Hn (e ha hc)) H8) ⟨_,mem_cons_of_mem _ (Di _ _),rfl⟩ hn};obtain⟨P1,r1,la,ae,i,aJ,S⟩:=HS true (q+2) hwb' (by simp) (by simp;omega);simp only[↓reduceIte,UW,show q+2-1=q+1 by omega]at ae i aJ S;obtain⟨P2,P3,lb,al,x,ad,Y⟩:=LO false (q+1) (e aJ hwc') (by simp) (by simp);simp only[UV,↓reduceIte,UX,show q+1+1=q+2 by omega]at al x ad Y;have f:E'=P1++[.u]++P2++[.d]++P3:=by{rw[show E'=wb'++wc' from rfl,ae];simp only[append_assoc,cons_append];rw[al];simp};have ag:j=[.u]++P1++[.u]++P2++[.d]++P3++[.d]:=by{simp[j,f]};by_cases ai:A=R;{subst ai;exact P [.u,.d] (by rw[ag];simp;omega) (e Hn H8) (by simpa[Bh]using aw) ⟨_,mem_cons_of_mem _ (Di _ _),rfl⟩};have ab:∀{l},AY G (false,l,q+1) [.u] (true,l,q+2):=⟨rfl,by simp[AY,Bp];omega⟩;have ac:∀{l},AY G (true,l,q+2) [.d] (false,l,q+1):=⟨rfl,by simp[AY,Bp];omega⟩;have V:la≠lb:=λh=>by{subst h;exact n (by rw[f];simp[append_assoc]) (by simp) i (e (e ab x) ac) ad};have o:∀a b c:L,a≠b->c=a\/c=b:=by{decide};have az:∀v∈AW (true,la,q+2) P2,q+1<=v.2.2/\v.2.2<=q+2 := (Fn (e i ab) (Fn (e (e i ab) x) (by rwa[show E'=(P1++[.u]++P2)++([.d]++P3)by simp[f,append_assoc]]at g)).1).2;have O:∀v∈AW (true,la,q+2) P2,v.2.2=q+2:=λv U=>by{by_contra aO;obtain⟨pa,pb,aH,aZ,aN⟩:=Jm x U;obtain⟨Q1',aU,lc,aq,hQ1',ah,_⟩:=HS false (q+1) aZ (by simp) (by have:=az v U;simp;omega);simp only[UV,↓reduceIte,UX,show q+1+1=q+2 by omega]at aq hQ1' ah;have aK:E'=P1++[.u]++Q1'++[.d]++(aU++pb)++[.d]++P3:=by{simp[f,aH,aq,append_assoc]};obtain rfl|rfl:=o la lb lc V;{exact n (by rw[aK];simp[append_assoc]) (by simp) i (e (e ab hQ1') ac) (e (e (e ah aN) ac) ad)};{exact n (by rw[aK];simp[append_assoc]) (by simp) (e (e i ab) hQ1') (e ac (e ah aN)) (e ac ad)}};have ar:=Lp x O;by_cases hm:A=la;{have aW:R=lb:=(o la lb R V).resolve_left (hm▸Vo ai);subst hm;subst aW;have k:AY G (true,A,q+1) P2 (true,R,q+1):=by{simpa[show q+2+-1=q+1 by omega]using Kz (-1) x};refine P ([.u]++P2++[.d]) (by rw[ag];simp;omega) (e (e Hn k) H8) ?_ ⟨_,mem_cons_of_mem _ (Di _ _),rfl⟩;simp only[cons_append,nil_append,Bh];rw[B6 k,H7 ar,nil_append];simpa[Bh]using aw};{have aM:A=lb:=(o la lb A V).resolve_left hm;have aX:R=la:=(o la lb R V).resolve_right (aM▸Vo ai);subst aM;subst aX;have aR:=Lp i λv U=>by{have h1:=(Fn i (by rwa[show E'=P1++([.u]++P2++[.d]++P3)by simp[f,append_assoc]]at g)).1 v U;have h2:=S v U;dsimp only at *;omega};have aQ:=Lp ad λv U=>by{have h1:=(Fn (e (e (e i ab) x) ac) (by rwa[show E'=(P1++[.u]++P2++[.d])++P3 by simp[f,append_assoc]]at g)).2 v U;have h2:=Y v U;dsimp only at *;omega};have m:AY G (false,A,q) P3 (true,R,q):=by{simpa[add_neg_cancel_right]using Kz (-1) ad};have k:AY G (true,R,q) P2 (true,A,q):=by{simpa[add_neg_cancel_right]using Kz (-2) x};have aL:AY G (true,A,q) P1 (false,R,q):=by{simpa[add_neg_cancel_right]using Kz (-1) i};refine P (P3++P2++P1) (by rw[ag];simp;omega) (e (e m k) aL) (by rw[B6 (e m k),B6 m,H7 aQ,H7 ar,H7 aR];exact .nil _) ⟨(true,R,q),(BQ (e m k)).mpr (Uf ((BQ m).mpr (Uf (IF m)))),rfl⟩}}
def GX:c1_E->c1_E | .p s l=>.p (!s) l | .u=>.d | .d=>.u
def Dx(u:Cx):Cx:=(!u.1,u.2.1,-u.2.2)
def JB(G:FG)(u v:Uc):Prop:=G (!u.1,u.2) (!v.1,v.2)
lemma KU(s:Cx)(x:c1_E):Bp (Dx s) (GX x)=Dx (Bp s x):=by cases x<;>simp[Dx,GX,Bp]<;>omega
lemma LQ(h:AY G s w t):AY (JB G) (Dx s) (w.map GX) (Dx t):=by{induction w generalizing s with|nil=>exact h▸rfl | cons x _ a=>exact⟨by cases x<;>simpa[Ku,JB,Dx,GX]using h.1,KU _ _▸a h.2⟩}
lemma JC(s:Cx):∀w,AW (Dx s) (w.map GX)=(AW s w).map Dx
 | []=>rfl | x::xs=>by simp[AW,KU,JC (Bp s x) xs]
lemma Ia(pA pB:ℤ):∀q ab w,Br pB pA (-q) (ab.2,ab.1) (w.map GX)=((Br pA pB q ab w).2,(Br pA pB q ab w).1)
 | _,_,[]=>rfl
 | q,ab,x::xs=>by
  cases x<;>simp only[Br,List.map_cons,Bh,Dw,GX]
  . exact Ia pA pB q ab xs
  . rw[show -q-1=-(q+1)by omega,show ab.2 - -(q+1)-pA=ab.2+(q+1)-pA by omega];exact Ia pA pB (q+1) (max ab.1 (ab.2+(q+1)-pA),ab.2) xs
  . rw[show -q+1=-(q-1)by omega,show ab.1+-(q-1)-pB=ab.1-(q-1)-pB by omega];exact Ia pA pB (q-1) (ab.1,max ab.2 (ab.1-(q-1)-pB)) xs
def GY(a:L)(k:ℤ):ℕ->Ud (L×ℤ) | 0=>[] | m+1=>(a,k)::GY a (if a then k+1 else k-1) m
def Cm(u:L)(m:ℕ)(k a b:ℤ):Prop:=m=0\/if u then a<k/\k+(m:ℤ)-1<=b else k<a/\b<=k-(m:ℤ)+1
lemma E4(g:AY G s w t)(a:L)(m:ℕ)(k:ℤ)(h:Cm a m k s.2.2 t.2.2):Sublist (GY a k m) (Bh s.2.2 w):=by{induction m generalizing s w k with| zero=>{exact nil_sublist _} | succ m f=>{(obtain⟨w1,w2,l,rfl,b,c,_⟩:=HS a k g (by cases a<;>simp[Cm]at h ⊢<;>omega) (by cases a<;>simp[Cm]at h ⊢<;>omega));(have e:=f c (if a then k+1 else k-1) (by cases m;exact Uf rfl;cases a<;>simp[Cm]at h ⊢<;>omega));rw[B6 b];cases a<;>simp only[Bh,GY,↓reduceIte,UV,sub_add_cancel,add_sub_cancel_right]at e ⊢ <;> exact(Sublist.cons_cons _ e).trans (sublist_append_right _ _)}}
lemma IG{a b:Cx}{g:Ud c1_E}{c:Ud (L×ℤ)}(h:AY G s w1 a)(i:AY G a w2 b)(j:AY G b g t) u1 m1 k1 u2 m2 k2 u3 m3 k3 (f:c=GY u1 k1 m1++GY u2 k2 m2++GY u3 k3 m3) (e:Cm u1 m1 k1 s.2.2 a.2.2/\Cm u2 m2 k2 a.2.2 b.2.2/\Cm u3 m3 k3 b.2.2 t.2.2):Sublist c (Bh s.2.2 (w1++(w2++g))):=by{rw[f,B6 h,B6 i,append_assoc];exact Sublist.append (E4 h u1 m1 k1 e.1) (Sublist.append (E4 i u2 m2 k2 e.2.1) (E4 j u3 m3 k3 e.2.2))}
end c1_S1
def B7(s l:L):Nat:=(if s then 2 else 0)+(if l then 1 else 0)
def BU:Nat->Uc | 0=>Ab | 1=>Ac | 2=>Ui | _=>Aa
@[local simp] lemma Lq(s l:L):BU (B7 s l)=(s,l):=by cases s<;>cases l<;>rfl
lemma E5(s l:L):B7 s l<4:=by cases s<;>cases l<;>decide
def KA(u v:Nat):Nat:=u*3+if v<u then v else v-1
def FU:Ud L->Nat | []=>0 | b::bs=>(if b then 1 else 0)+2*FU bs
def CV(a:FG)[DecidableRel a]:Nat:=FU ((List.range 4).flatMap λu=>((List.range 4).filter (·≠u)).map λv=>decide (a (BU u) (BU v)))
lemma KB(a:FG)[DecidableRel a]:CV a<4096:=by{(have h:∀c,FU c<2 ^ c.length:=λc=>by{induction c with|nil=>decide | cons b _ f=>cases b<;>simp[FU,Nat.pow_succ]<;>omega});have e:((List.range 4).flatMap λu=>((List.range 4).filter (·≠u)).map λv=>decide (a (BU u) (BU v))).length=12:=by{simp[List.range_succ]};exact(h _).trans_le (by rw[e];decide)}
lemma MS(a b i:Nat):testBit (lor a b) i=(testBit a i||testBit b i):=Nat.testBit_or a b i
@[local simp] lemma LR(m k i:Nat):testBit (div m (2 ^ k)) i=testBit m (i+k):=by{change testBit (m / 2 ^ k) i=_;rw[<-Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight,VF]}
@[local simp] lemma KC(m k i:Nat):testBit (m*2 ^ k) i=(decide (k<=i)&&testBit m (i-k)):=by{rw[<-Nat.shiftLeft_eq,Nat.testBit_shiftLeft]}
@[local simp] lemma M1(m i:Nat):testBit (div m 4) i=testBit m (i+2):=LR m 2 i
@[local simp] lemma M2(m i:Nat):testBit (m*4) i=(decide (2<=i)&&testBit m (i-2)):=KC m 2 i
@[local simp] lemma M3(m i:Nat):testBit (div m 64) i=testBit m (i+6):=LR m 6 i
@[local simp] lemma M4(m i:Nat):testBit (m*64) i=(decide (6<=i)&&testBit m (i-6)):=KC m 6 i
def Fo(g p:Nat):L:=!beq (land g p) 0
lemma LS(c:FG)[DecidableRel c]{u v:Nat}(h:u<4)(i:v<4)(g:u≠v) :
 testBit (CV c) (KA u v)=decide (c (BU u) (BU v)):=by
 have e:∀(a:Ud L) k,testBit (FU a) k=a.getD k K:=λa=>by
  induction a with|nil=>intro _;simp[FU] | cons b a f=>intro k;cases k with
   | zero=>cases b<;>simp[FU,Nat.testBit_zero]
   | succ _=>dsimp only[FU];rw[Nat.testBit_succ,show((if b then 1 else 0)+2*FU a) / 2=FU a by cases b<;>(simp;try omega),f];rfl
 rw[CV,e]
 match u,v with
 | 0,1 | 0,2 | 0,3 | 1,0 | 1,2 | 1,3 | 2,0 | 2,1 | 2,3 | 3,0 | 3,1 | 3,2=>rfl
 | 0,0 | 1,1 | 2,2 | 3,3 | _+4,_ | _,_+4=>omega
structure E12 where
 e01:L
 e02:L
 e03:L
 e10:L
 e12:L
 e13:L
 e20:L
 e21:L
 e23:L
 e30:L
 e31:L
 e32:L
def C4(g:Nat):E12:=⟨Fo g 1,Fo g 2,Fo g 4,Fo g 8,Fo g 16,Fo g 32,Fo g 64,Fo g 128,Fo g 256,Fo g 512,Fo g 1024,Fo g 2048⟩
def EV(e:E12)(m:Nat):Nat:=let c:=land m 0x1111;let b:=land (div m 2) 0x1111;let f:=land (div m 4) 0x1111;let a:=land (div m 8) 0x1111;let j:=lor (bif e.e01 then Nat.mul c 2 else 0) (lor (bif e.e02 then Nat.mul c 4 else 0) (bif e.e03 then Nat.mul c 8 else 0));let h:=lor (bif e.e10 then b else 0) (lor (bif e.e12 then Nat.mul b 4 else 0) (bif e.e13 then Nat.mul b 8 else 0));let g:=lor (bif e.e20 then f else 0) (lor (bif e.e21 then Nat.mul f 2 else 0) (bif e.e23 then Nat.mul f 8 else 0));let i:=lor (bif e.e30 then a else 0) (lor (bif e.e31 then Nat.mul a 2 else 0) (bif e.e32 then Nat.mul a 4 else 0));lor (lor j h) (lor g i)
def Lr:Nat->Nat | 0=>1 | 1=>16 | 2=>256 | _=>4096
def DA(m q:Nat):Nat:=mod (div m (Lr q)) 16
def CW(v q:Nat):Nat:=Nat.mul v (Lr q)
def B8(a:Nat->Nat):Nat->Nat->Ug Nat
 | 0,_=>Uj
 | k+1,m =>
  bif beq m 0 then T 0 else
  let b:=lor m (a m)
  bif beq b m then T m else B8 a k b
def Bd(a:Nat)(e:E12)(m:Nat):Nat:=let b:=Nat.mul (land m 0x3333) 64;let c:=div (land m 0xCCCC) 64;land (lor (EV e m) (lor b c)) a
def Ed(a:Nat)(f:L)(b m:Nat):Nat:=bif beq m 0 then 0 else bif f then let c:=Nat.mul (land m 0x3333) 4;let j:=bif ble 1 b then CW (DA c 0) 1 else 0;let h:=bif ble 2 b&&ble 2 a then CW (DA c 1) 2 else 0;let g:=bif ble 3 b&&ble 3 a then CW (DA c 2) 3 else 0;lor j (lor h g)else let e:=land (div m 4) 0x3333;let h:=bif ble b 0 then CW (DA e 1) 0 else 0;let g:=bif ble b 1 then CW (DA e 2) 1 else 0;let i:=bif ble b 2&&ble 3 a then CW (DA e 3) 2 else 0;lor h (lor g i)
def GZ(e:E12)(f c:Nat):Ud (L×Nat)->Nat->Ud Nat->Ud Nat
 | [],_,_=>[]
 | (isP,qt)::ts,prevNew,prevOld::rest =>
  match rest with
  | []=>[]
  | curOld::_ =>
   let g:=bif beq curOld 0 then 0 else EV e curOld
   let b:=Ed f isP qt (lor prevOld c)
   let a:=lor curOld (lor g (lor b prevNew))
   a::GZ e f c ts a rest
 | _,_,[]=>[]
def IH(e:E12)(j c:Nat)(f:Ud (L×Nat))(i:Nat)(k:Ud Nat):Nat×Ud Nat :=
 let b:=EV e i
 let nv':=lor i (land b 3)
 let a:=CW (land b 12) j
 match k with
 | []=>(nv',[])
 | g::rest =>
  let h:=bif beq g 0 then 0 else EV e g
  let v0':=lor g (lor h a)
  (nv',v0'::GZ e c (CW i j) f v0' (g::rest))
def Fc:Ud Nat->Nat | []=>0 | [x]=>x | _::xs=>Fc xs
def Dj(e:E12)(i b g a:Nat)(c:Ud (L×Nat)):Nat->Nat->Ud Nat->Nat
 | 0,_,vs=>DA (Fc vs) g
 | k+1,nv,vs =>
  let f:=DA (Fc vs) g
  bif beq (land a f) a then f
  else let h:=IH e i b c nv vs;Dj e i b g a c k h.1 h.2
def Ct:Ud (L×Nat)->Ud Nat | []=>[0] | _::xs=>0::Ct xs
def Hx(a b:Nat):L:=beq (land a b) a
def Dk(e:E12)(g c f a:Nat)(b:Ud (L×Nat)):L:=bif beq a 0 then Q else Hx a (Dj e g c f a b 11 1 (Ct b))
def C8(id:Nat):Ud (L×Nat) :=
 match id with
 | 0=>[(Q,2),(K,1)]
 | 1=>[(K,0),(Q,1)]
 | 2=>[(Q,2),(K,1),(K,0),(Q,1)]
 | 3=>[(K,0),(Q,1),(Q,2),(K,1)]
 | 4=>[(Q,2),(Q,3),(K,2),(K,1),(K,0),(Q,1),(Q,2)]
 | 5=>[(K,0),(Q,1),(Q,2),(Q,3),(K,2)]
 | 6=>[(K,1),(K,0),(Q,1),(Q,2),(Q,3),(K,2),(K,1)]
 | _=>[(Q,3),(K,2),(K,1),(K,0),(Q,1)]
lemma KD{a b v:Nat}(c:Hx a b=Q)(e:testBit a v=Q):testBit b v=Q:=by{have:=Vw (testBit · v) (Vh c);simp[e]at this;exact this}
lemma LU{q:Nat}(a:q<4):Lr q=2 ^ (4*q):=by match q with|0 | 1 | 2 | 3=>rfl | _+4=>omega
lemma Ib{m q v:Nat}(b:q<4)(a:v<4):testBit (DA m q) v=testBit m (4*q+v):=by{dsimp only[DA];rw[LU b];change testBit (div m (2 ^ (4*q)) % 2 ^ 4) v=_;rw[Nat.testBit_mod_two_pow];simp[a,VF]}
lemma JD{x q b v:Nat}(e:q<4)(g:v<4)(f:∀j ≥ 4,testBit x j=K):testBit (CW x q) (4*b+v)=(decide (q=b)&&testBit x v):=by{simp only[CW,LU e,Nat.mul_def,KC];by_cases a:q=b;{subst a;simp[show 4*q<=4*q+v by omega,show 4*q+v-4*q=v by omega]};by_cases c:4*q<=4*b+v<;>simp[a,c];exact f _ (by omega)}
lemma LV{g m q v:Nat}(y:q<4)(w:v<4) :
 testBit (EV (C4 g) m) (4*q+v)=Q↔∃u<4,u≠v/\testBit g (KA u v)=Q/\testBit m (4*q+u)=Q:=by
 have j:∀i<16,testBit 0x1111 i=decide (i % 4=0):=by decide
 have c:∀k,Fo g (2 ^ k)=testBit g k:=λk=>by
  dsimp only[Fo];cases h:testBit g k
  . rw[show land g (2 ^ k)=0 from Vi λi=>by by_cases e:k=i;subst e;simp[h];simp[e]];rfl
  . cases o:beq (land g (2 ^ k)) 0;rfl;have:=Vw (testBit · k) (Vh o);simp[h]at this
 let t (k u:Nat) (v':Fin 4):=bif Fo g (2 ^ k)then Nat.mul (land (div m (2 ^ u)) 0x1111) (2 ^ v'.1)else 0
 have n:∀(k u:Nat) (v':Fin 4),testBit (t k u v') (4*q+v)=Q↔testBit g k=Q/\v'.1=v/\testBit m (4*q+u)=Q:=λk u v'=>by
  dsimp only[t];rw[c];cases testBit g k;· simp
  have:=v'.2;simp;rw[j _ (by omega:4*q+v-v'.1<16)];simp
  exact⟨λ⟨_,hm',l⟩=>⟨by omega,by simpa[show 4*q+v-v'.1+u=4*q+u by omega]using hm'⟩,
   λ⟨r,hm'⟩=>⟨by omega,by simpa[show 4*q+v-v'.1+u=4*q+u by omega]using hm',by omega⟩⟩
 have f:EV (C4 g) m =
  lor (lor (lor (t 0 0 1) (lor (t 1 0 2) (t 2 0 3))) (lor (t 3 1 0) (lor (t 4 1 2) (t 5 1 3))))
   (lor (lor (t 6 2 0) (lor (t 7 2 1) (t 8 2 3))) (lor (t 9 3 0) (lor (t 10 3 1) (t 11 3 2)))):=by
  dsimp only[EV,C4,t];simp only[show(0:Fin 4).1=0 from rfl,Nat.pow_zero,show div m 1=m from Nat.div_one m,show ∀x,Nat.mul x 1=x from Nat.mul_one];rfl
 have b:∀a:Nat->Prop,(∃u<4,a u)↔a 0\/a 1\/a 2\/a 3:=λa =>
  ⟨λ⟨u,s,h⟩=>by match u with|0 | 1 | 2 | 3=>simp_all | _+4=>omega,by rintro(h | h | h | h)<;>exact⟨_,by decide,h⟩⟩
 rw[f,b];simp[n]
 match v with|0 | 1 | 2 | 3=>simp[KA];try grind | _+4=>omega
section c1_S2
variable {G : FG}
def CN(qLo:ℤ)(a:Ud (L×Nat)):Ud (L×ℤ):=a.map λx=>(x.1,qLo+(x.2:ℤ))
abbrev KE(qLo:ℤ)(q0 qMax qR:Nat)(R:ℤ):Prop:=qLo+(q0:ℤ)=0/\q0<=qMax/\qR<=qMax/\2<=qMax/\qMax<=3/\qLo+(qR:ℤ)=R
lemma MT{e:Nat}(y:2<=e)(P:e<=3){k:L}{n m q v:Nat}(U:q<=e)(A:v<4)(h:testBit (Ed e k n m) (4*q+v)=Q):if k then 1<=q/\q<=n/\2<=v/\testBit m (4*(q-1)+(v-2))=Q else q+1<=e/\n<=q/\v<2/\testBit m (4*(q+1)+(v+2))=Q:=by{have l:∀i<16,testBit 0x3333 i=decide (i % 4<2):=by{decide};have g:∀(c:L)(x a b:Nat),a<4->b<4->testBit (bif c then CW (DA x a) b else 0) (4*q+v)=Q->c=Q/\q=b/\testBit x (4*a+v)=Q:=λc x a b R O f=>by{cases c;simp at f;have w:∀j ≥ 4,testBit (DA x a) j=K:=λj S=>by{dsimp only[DA];change testBit (_ % 2 ^ 4) j=_;rw[Nat.testBit_mod_two_pow];simp[show ¬j<4 by omega]};simp[JD O A w,Ib R A]at f;exact⟨rfl,f.1.symm,f.2⟩};dsimp only[Ed]at h;cases z:beq m 0;swap;simp[z]at h;(rw[z]at h;cases k<;>simp only[↓reduceIte,UV,Vs,Vt,MS,or_eq_true]at h ⊢);({suffices q+1<=e/\n<=q/\testBit (land (div m 4) 0x3333) (4*(q+1)+v)=Q by{obtain⟨s,t,f⟩:=this;simp at f;rw[l _ (by omega:4*(q+1)+v<16)]at f;simp at f;exact⟨s,t,by omega,by simpa[show 4*(q+1)+v+2=4*(q+1)+(v+2)by omega]using f.1⟩};obtain h|h|h:=h<;>(obtain⟨o,rfl,r⟩:=g _ _ _ _ (by omega) (by omega) h;simp[Nat.ble_eq]at o;exact⟨by omega,by omega,r⟩)});{suffices 1<=q/\q<=n/\testBit (Nat.mul (land m 0x3333) 4) (4*(q-1)+v)=Q by{obtain⟨s,t,f⟩:=this;simp at f;rw[l _ (by omega:4*(q-1)+v-2<16)]at f;simp at f;exact⟨s,t,by omega,by simpa[show 4*(q-1)+v-2=4*(q-1)+(v-2)by omega]using f.2.1⟩};obtain h|h|h:=h<;>(obtain⟨o,rfl,r⟩:=g _ _ _ _ (by omega) (by omega) h;simp[Nat.ble_eq]at o;exact⟨by omega,by omega,r⟩)}}
def KF(G:FG)(a:ℤ)(k:Nat)(b:Ud (L×ℤ))(q v:Nat):Prop:=∃w,w.length<=k/\AY G (K,K,0) w ((BU v).1,(BU v).2,a+(q:ℤ))/\c1_SD (Bh 0 w) b/\DF (K,K,0) w
def Ic(G:FG)(b:ℤ)(c k:Nat)(a:Ud (L×Nat))(e:Nat)(f:Ud Nat):Prop:=e<4/\f.length=a.length+1/\(∀v<2,testBit e v=Q->∃w,w.length ≤ k/\AY G (K,K,0) w ((BU v).1,(BU v).2,0)/\Bh 0 w=[])/\(∀i ≤ a.length,∀q ≤ c,∀v<4,testBit (f.getD i 0) (4*q+v)=Q->KF G b k (CN b (a.take i)) q v)
lemma L0[DecidableRel G]{R:ℤ}{q0 f k:Nat}(aI:R+(q0:ℤ)=0)(aR:q0<=f)(aA:2<=f)(a5:f<=3){V:Ud (L×Nat)}{nv:Nat}{vs:Ud Nat}(a7:Ic G R f k V nv vs):let st:=IH (C4 (CV G)) q0 f V nv vs;Ic G R f (k+1) V st.1 st.2:=by{set e:=C4 (CV G);obtain⟨n,ap,aq,aF⟩:=a7;let S k' p m:=∀q ≤ f,∀v<4,testBit m (4*q+v)=true->KF G R k' (CN R p) q v;have aw:∀{x b u:Nat},x<2 ^ b->b<=u->testBit x u=false:=λhx hb=>Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hb));have al:∀{x u:Nat},x<4->testBit x u=true->u<2:=λ{x u} hx hu=>by{by_contra h;exact Bool.false_ne_true (aw (b:=2) (u:=u) hx (by omega)▸hu)};have ab:∀{m q v},q<4->v<4->testBit (EV e m) (4*q+v)=true->∃u<4,testBit m (4*q+u)=true/\G (BU u) (BU v):=λo l t=>by{obtain⟨u,hu,a1,a6,hm⟩:=(LV o l).mp t;exact⟨u,hu,hm,Vq (by rwa[LS G hu l a1]at a6)⟩};have y:∀{k' p a b},S k' p a->S k' p b->S k' p (lor a b):=λha hb q o v l t=>by{simp at t;exact t.elim (ha q o v l) (hb q o v l)};have ag:∀{p m},S k p m->S (k+1) p m:=λhm q o v l t=>let⟨w,P,r⟩:=hm q o v l t;⟨w,by omega,r⟩;have aC:∀{p m},S k p m->S (k+1) p (bif beq m 0 then 0 else EV e m):=λ{p m} hm q o v l t=>by{cases hz:beq m 0;swap;simp[hz]at t;rw[hz]at t;simp only[Vs]at t;obtain⟨u,hu,a0,hG⟩:=ab (by omega) l t;obtain⟨w,P,g,hd,z,hz,av⟩:=hm q o u hu a0;exact⟨w++[.p (BU v).1 (BU v).2],by simp;omega,Cl g (w2:=[.p (BU v).1 (BU v).2]) ⟨hG,rfl⟩,by rw[B6 g];simpa[Bh]using hd,z,(BQ g).mpr (Uf hz),av⟩};have s:∀v<4,testBit (EV e nv) v=true->∃w,w.length<=k+1/\AY G (false,false,0) w ((BU v).1,(BU v).2,0)/\Bh 0 w=[]/\(2<=v->DF (false,false,0) w):=λv l t=>by{obtain⟨u,_,aP,hG⟩:=ab (q:=0) (by omega) l (by simpa using t);obtain⟨w,P,g,o⟩:=aq u (al n (by simpa using aP)) (by simpa using aP);exact⟨w++[.p (BU v).1 (BU v).2],by simp;omega,Cl g (w2:=[.p (BU v).1 (BU v).2]) ⟨hG,rfl⟩,by rw[B6 g,o];rfl,λaz=>⟨_,(BQ g).mpr (Ae (mem_cons_of_mem _ (Di _ _))),by match v with|2 | 3=>rfl | 0 | 1 | _+4=>omega⟩⟩};have am:∀q' v',v'<4->testBit (CW nv q0) (4*q'+v')=true->q'=q0/\v'<2/\testBit nv v'=true:=λq' v' hv' h'=>by{rw[JD (by omega) hv' (λ_ hj=>aw (b:=2) n (by omega))]at h';simp at h';exact⟨h'.1.symm,al n h'.2,h'.2⟩};cases vs with|nil=>simp at ap | cons v0 aO =>{dsimp only[IH];have as:S k [] v0:=λq o v l h=>by{simpa[CN]using aF 0 (Vk _) q o v l (by simpa using h)};have aD:S (k+1) [] (CW (land (EV e nv) 12) q0):=λq o v l h=>by{rw[JD (by omega) l (λ_ hj=>by simp[aw (by decide:12<2 ^ 4) hj])]at h;simp at h;obtain⟨rfl,aH,aY⟩:=h;obtain⟨w,P,g,hq',af⟩:=s v l aH;exact⟨w,P,by rw[aI];exact g,by rw[hq'];exact .nil _,af (by match v with|0 | 1=>cases aY | 2 | 3=>omega | _+4=>omega)⟩};have hv0':=y (ag as) (y (aC as) aD);(have ar:∀(c ts:Ud (L×Nat))(ae Y:Nat)(rs:Ud Nat),rs.length=ts.length->S (k+1) c ae->S k c Y->(∀j<ts.length,S k (c++ts.take (j+1)) (rs.getD j 0))->let aG:=GZ e f (CW nv q0) ts ae (Y::rs);aG.length=ts.length/\∀j<ts.length,S (k+1) (c++ts.take (j+1)) (aG.getD j 0):=by{intro c ts;induction ts generalizing c with| nil=>{intro _ _ _ _ _ _ _;exact⟨rfl,λ_ hj=>by simp at hj⟩} | cons t0 ts ih=>{obtain⟨ah,qt⟩:=t0;intro ae Y rs aE aZ aB aa;cases rs with|nil=>simp at aE | cons X rs' =>{have U:S k (c++[(ah,qt)]) X:=by{simpa using aa 0 (by simp)};(have aN:S (k+1) (c++[(ah,qt)]) (Ed f ah qt (lor Y (CW nv q0))):=λq o v l h=>by{(have ad:=MT aA a5 o l h;cases ah<;>simp only[↓reduceIte,UV]at ad);{obtain⟨aJ,a4,az,O⟩:=ad;simp at O;have au:=O.resolve_right λh2=>by{have:=(am (q+1) (v+2) (by omega) h2).2.1;omega};obtain⟨w,P,g,hd,z,hz,av⟩:=aB (q+1) aJ (v+2) (by omega) au;have ac:BU (v+2)=(true,(BU v).2)/\(BU v).1=false:=by{match v with|0 | 1=>exact⟨rfl,rfl⟩ | _+2=>omega};rw[ac.1]at g;exact⟨w++[.d],by simp;omega,Cl g (w2:=[.d]) ⟨rfl,by simp[AY,Bp,ac.2];omega⟩,by rw[B6 g,CN,map_append];exact EC hd (.minus (by dsimp only;omega) (.nil _)),z,(BQ g).mpr (Uf hz),av⟩};{obtain⟨aJ,a4,az,O⟩:=ad;simp at O;have ac:BU (v-2)=(false,(BU v).2)/\(BU v).1=true:=by{match v with|2 | 3=>exact⟨rfl,rfl⟩ | 0 | 1 | _+4=>omega};have aW:∃w,w.length<=k/\AY G (false,false,0) w (false,(BU v).2,R+((q-1:Nat):ℤ))/\c1_SD (Bh 0 w) (CN R c):=by{obtain au|aX:=O;{obtain⟨w,P,g,hd,_⟩:=aB (q-1) (by omega) (v-2) (by omega) au;exact⟨w,P,by rwa[ac.1]at g,hd⟩};{obtain⟨aK,hv',aT⟩:=am (q-1) (v-2) (by omega) aX;obtain⟨w,P,g,hq''⟩:=aq (v-2) hv' aT;exact⟨w,P,by rw[aK,aI];rwa[ac.1]at g,by rw[hq''];exact .nil _⟩}};obtain⟨w,P,g,hd⟩:=aW;exact⟨w++[.u],by simp;omega,Cl g (w2:=[.u]) ⟨rfl,by simp[AY,Bp,ac.2];omega⟩,by rw[B6 g,CN,map_append];exact EC hd (.plus (by dsimp only;omega) (.nil _)),_,(BQ g).mpr (Ae (mem_cons_of_mem _ (Di _ _))),rfl⟩}});have A:=y (ag U) (y (aC U) (y aN (λq o v l t=>let⟨w,P,g,hd,af⟩:=aZ q o v l t;⟨w,P,g,by rw[CN,map_append,<-append_nil (Bh 0 w)];exact EC hd (.nil [_]),af⟩)));have aQ:=ih (c++[(ah,qt)]) _ X rs' (by simpa using aE) A U λj hj=>by{simpa[append_assoc]using aa (j+1) (by simp;omega)};refine⟨Vw (·+1) aQ.1,λj hj=>?_⟩;cases j with|zero=>simpa[GZ]using A | succ j'=>simpa[GZ,append_assoc]using aQ.2 j' (by simpa using hj)}}});have t:=ar [] V _ v0 aO (by simpa using ap) hv0' as λj hj=>by{simpa using aF (j+1) (by omega)};refine⟨by change nv ||| _<2 ^ 2;exact Nat.or_lt_two_pow n (lt_of_le_of_lt Nat.and_le_right (by decide)),Vw (·+1) t.1,λv l ht'=>?_,λi hi=>?_⟩;{simp at ht';obtain h|⟨h,_⟩:=ht';{obtain⟨w,P,g,o⟩:=aq v l h;exact⟨w,by omega,g,o⟩};{obtain⟨w,P,g,o,_⟩:=s v (by omega) h;exact⟨w,P,g,o⟩}};{cases i with|zero=>exact λq o v l h=>by{simpa only[take_zero,CN,map_nil]using hv0' q o v l (by simpa using h)} | succ i'=>simpa using t.2 i' (by omega)}}}
lemma JE[DecidableRel G]{qLo O:ℤ}{q0 c qR l:Nat}{t1 tp:L}{m:Ud (L×Nat)}{w0:Ud c1_E}
 (V:KE qLo q0 c qR O) (Y:Sublist (CN qLo m) (Bh 0 w0))
 (g:testBit (Dj (C4 (CV G)) q0 c qR l m 11 1 (Ct m)) (B7 t1 tp)=Q):Go G t1 tp O w0:=by
 obtain⟨ab,o,U,A,aa,hR⟩:=V
 have s:∀{a:Ud (L×Nat)} {b:Ud Nat},b.length=a.length+1->Fc b=b.getD a.length 0:=by
  intro a b;induction b generalizing a with
  | nil=>simp
  | cons _ xs y=>intro h;cases xs with
   | nil=>cases a with|nil=>rfl | cons _ _=>simp at h
   | cons _ _=>cases a with|nil=>simp at h | cons _ _=>exact y (by simpa using h)
 have n:∀{k k' z x} (v:Nat),k<=k'->Ic G qLo c k m z x->v<4->testBit (DA (Fc x) qR) v=Q->KF G qLo k' (CN qLo m) qR v:=λv hk j q g=>by
  rw[Ib (by omega) q,s j.2.1]at g;obtain⟨w,X,r⟩:=j.2.2.2 m.length le_rfl qR U v q g;exact⟨w,by omega,by simpa using r⟩
 have R:∀{f k z x},Ic G qLo c k m z x ->
  ∀v<4,testBit (Dj (C4 (CV G)) q0 c qR l m f z x) v=Q->KF G qLo (k+f) (CN qLo m) qR v:=by
  intro f;induction f with
  | zero=>intro _ _ _ j v q g;exact n v le_rfl j q g
  | succ f y =>
   intro k z x j v q g;dsimp only[Dj]at g;cases V:beq (land l (DA (Fc x) qR)) l<;>rw[V]at g
   . obtain⟨w,X,r⟩:=y (L0 ab o A aa j) v q g;exact⟨w,by omega,r⟩
   . exact n v (by omega) j q g
 have e:∀a:Ud (L×Nat),(Ct a).length=a.length+1/\∀i ≤ a.length,(Ct a).getD i 0=0:=λa=>by
  induction a with|nil=>exact⟨rfl,λi S=>by cases i<;>rfl⟩ | cons _ _ y=>exact⟨by simp[Ct,y.1],λi S=>by cases i with|zero=>rfl | succ i'=>exact y.2 i' (by simpa using S)⟩
 have t:Ic G qLo c 0 m 1 (Ct m) :=
  ⟨by decide,(e m).1,λv q g=>by match v with|0=>exact⟨[],le_rfl,rfl,rfl⟩ | 1=>cases g | _+2=>omega,λi S _ _ _ _ g=>by rw[(e m).2 i S]at g;simp at g⟩
 obtain⟨w,X,hw,hd,P⟩:=R t _ (E5 _ _) g
 rw[Lq,hR]at hw;exact⟨w,by simpa using X,hw,Hm hd (Hl Y),P⟩
end c1_S2
def Bx(g:Nat):L :=
 let e:=C4 g
 match B8 (Bd 0x0FF0 e) 10 16 with
 | none=>K | some i =>
 let a:=land i 0x0F00
 match B8 (Bd 0x0FF0 e) 10 a with
 | none=>K | some q =>
 let l:=land (DA q 1) 3
 let n:=bif beq l 0 then 0 else Dj e 1 2 1 l (C8 0) 11 1 (Ct (C8 0))
 bif !Hx l n then K else
 match B8 (Bd 0x00FF e) 10 16 with
 | none=>K | some c =>
 let b:=land c 0x000F
 match B8 (Bd 0x00FF e) 10 b with
 | none=>K | some s =>
 let o:=land (DA s 1) 3
 let r:=bif beq o 0 then 0 else Dj e 1 2 1 o (C8 1) 11 1 (Ct (C8 1))
 bif !Hx o r then K else
 let m :=
  bif beq n 3||beq a 0 then Q else
  match B8 (Bd 0x0FFF e) 14 a with
  | none=>K | some f =>
  match B8 (Bd 0x0FFF e) 14 (land f 0x000F)with
  | none=>K | some j =>
   let v:=land (DA j 1) 3
   bif Hx v n then Q else Dk e 1 2 1 v (C8 2)
 bif !m then K else
 bif beq r 3||beq b 0 then Q else
 match B8 (Bd 0x0FFF e) 14 b with
 | none=>K | some h =>
 match B8 (Bd 0x0FFF e) 14 (land h 0x0F00)with
 | none=>K | some k =>
  let t:=land (DA k 1) 3
  bif Hx t r then Q else Dk e 1 2 1 t (C8 3)
def BE(g:Nat):L :=
 let e:=C4 g
 match B8 (Bd 0xFFF0 e) 14 16 with
 | none=>K | some l =>
 match B8 (Bd 0xFFFF e) 18 (land l 0xF000)with
 | none=>K | some a =>
 match B8 (Bd 0xFFFF e) 18 (land a 0x000F)with
 | none=>K | some j =>
 let h:=DA j 2
 match B8 (Bd 0x0FFF e) 14 16 with
 | none=>K | some c =>
 match B8 (Bd 0xFFFF e) 18 (land c 0x000F)with
 | none=>K | some f =>
 match B8 (Bd 0xFFFF e) 18 (land f 0xF000)with
 | none=>K | some i =>
 let k:=DA i 2
 let b:=lor h k
 bif beq b 0 then Q else
 let m:=Dj e 1 3 2 b [(Q,2)] 11 1 (Ct [(Q,2)])
 bif !(bif Hx h m then Q else Dk e 1 3 2 h (C8 4))then K else
 bif Hx k m then Q else Dk e 1 3 2 k (C8 5)
def Bw(g:Nat):L :=
 let e:=C4 g
 match B8 (Bd 0x0FFF e) 14 256 with
 | none=>K | some a =>
 match B8 (Bd 0xFFFF e) 18 (land a 0x000F)with
 | none=>K | some h =>
 match B8 (Bd 0xFFFF e) 18 (land h 0xF000)with
 | none=>K | some j =>
 let i:=DA j 1
 match B8 (Bd 0xFFF0 e) 14 256 with
 | none=>K | some b =>
 match B8 (Bd 0xFFFF e) 18 (land b 0xF000)with
 | none=>K | some f =>
 match B8 (Bd 0xFFFF e) 18 (land f 0x000F)with
 | none=>K | some k =>
 let l:=DA k 1
 let c:=lor i l
 bif beq c 0 then Q else
 let m:=Dj e 2 3 1 c [(K,1)] 11 1 (Ct [(K,1)])
 bif !(bif Hx i m then Q else Dk e 2 3 1 i (C8 6))then K else
 bif Hx l m then Q else Dk e 2 3 1 l (C8 7)
lemma KG{c d:L}(h:(bif !c then K else d)=Q):c=Q/\d=Q:=by cases c<;>simp at h ⊢;exact h
section c1_S3
variable {G : FG}
lemma JF[DecidableRel G](c:∀u,¬G u u){b r n O:Nat}{qLo:ℤ}{s t:Cx}{w:Ud c1_E}(hf:B8 (Bd b (C4 (CV G))) r n=T O)(A:AY G s w t)(Y:∀u∈AW s w,qLo<=u.2.2/\u.2.2<=qLo+3/\∀v<4,testBit b (4*(u.2.2-qLo).toNat+v)=Q)(hs:testBit n (4*(s.2.2-qLo).toNat+B7 s.1 s.2.1)=Q):testBit O (4*(t.2.2-qLo).toNat+B7 t.1 t.2.1)=Q:=by{set e:=C4 (CV G);have h0:Bd b e 0=0:=by{simp[Bd,EV,show ∀k,div 0 k=0 from Nat.zero_div]};(have o:∀{k m0 m:Nat},B8 (Bd b e) k m0=T m->(∀i,testBit m0 i=Q->testBit m i=Q)/\(∀i,testBit (Bd b e m) i=Q->testBit m i=Q):=by{intro k;induction k with|zero=>intro _ _ h;cases h | succ _ X =>{intro m0 m h;dsimp only[B8]at h;cases hz:beq m0 0;({(rw[hz]at h;simp only[Vs]at h;cases y:beq (lor m0 (Bd b e m0)) m0<;>rw[y]at h);{obtain⟨V,S⟩:=X h;exact⟨λi z=>V i (by simp[z]),S⟩};{simp only[Vt,Vg]at h;subst h;exact⟨λ_=>id,λi z=>Vh y▸by simp[z]⟩}});{rw[hz]at h;simp only[Vt,Vg]at h;subst h;rw[Vh hz];exact⟨λ_=>id,λ_ z=>by rwa[h0]at z⟩}}});obtain⟨j,o⟩:=o hf;have h6:∀(l:L) q,q<3->6<=4*(q+1)+B7 Q l/\4*(q+1)+B7 Q l-6=4*q+B7 K l /\ testBit 0x3333 (4*q+B7 K l)=Q/\testBit 0xCCCC (4*(q+1)+B7 Q l)=Q:=by{decide};have a:=j _ hs;clear j hf h0 hs;induction w generalizing s with|nil=>exact A▸a | cons x _ X =>{obtain⟨R,l,g⟩:=s;have U:=Y _ (Di _ _);have f:=Y _ (mem_cons_of_mem _ (Di _ _));dsimp only at U f a;apply X A.2 (λu hu=>Y u (mem_cons_of_mem _ hu));apply o;dsimp only[Bd];simp[f.2.2 _ (E5 _ _)];cases x with| p s2 l2=>{have hG:G (R,l) (s2,l2):=A.1;have P:B7 R l≠B7 s2 l2:=λhe=>c _ ((by rw[<-Lq R l,<-Lq s2 l2,he]:(R,l)=(s2,l2))▸hG);have hg:testBit (CV G) (KA (B7 R l) (B7 s2 l2))=Q:=by{rw[LS G (E5 _ _) (E5 _ _) P];simp[hG]};dsimp only[Bp]at f ⊢;left;exact(LV (by omega) (E5 s2 l2)).mpr ⟨_,E5 _ _,P,hg,a⟩} | u=>{cases A.1;dsimp only[Bp]at f ⊢;have⟨V,S,h3,_⟩:=h6 l (g-qLo).toNat (by omega);right;left;rw[show(g+1-qLo).toNat=(g-qLo).toNat+1 by omega];exact⟨V,by rw[S];exact a,by rw[S];exact h3⟩} | d=>{cases A.1;dsimp only[Bp]at f ⊢;have⟨_,_,_,h4⟩:=h6 l (g-1-qLo).toNat (by omega);(right;right;rw[show 4*(g-1-qLo).toNat+B7 K l+6=4*((g-1-qLo).toNat+1)+B7 Q l by cases l<;>simp[B7]<;>omega,show(g-1-qLo).toNat+1=(g-qLo).toNat by omega]);exact⟨a,by simpa[show(g-1-qLo).toNat+1=(g-qLo).toNat by omega]using h4⟩}}}
lemma JG[DecidableRel G](a:∀u,¬G u u){c nm e b f:Nat}{qLo:ℤ}{s t:Cx}{w:Ud c1_E}(k:B8 (Bd c (C4 (CV G))) e b=T f)(h:AY G s w t)(i:∀u∈AW s w,qLo<=u.2.2/\u.2.2<=qLo+3/\∀v<4,testBit c (4*(u.2.2-qLo).toNat+v)=Q)(j:testBit b (4*(s.2.2-qLo).toNat+B7 s.1 s.2.1)=Q)(g:∀v<4,testBit nm (4*(t.2.2-qLo).toNat+v)=Q):testBit (land f nm) (4*(t.2.2-qLo).toNat+B7 t.1 t.2.1)=Q:=by{simp[JF a k h i j,g _ (E5 _ _)]}
lemma MG[DecidableRel G](a:∀u,¬G u u){O h k1 Y V X S qR:Nat}{qLo qY f:ℤ}{q s:L}{e:Cx}{m:Ud c1_E}(A:B8 (Bd O (C4 (CV G))) k1 V=T X)(y:B8 (Bd O (C4 (CV G))) Y (land X h)=T S)(t:qR<4)(z:(f-qLo).toNat=qR)(o:AY G e m (q,s,f))(w:∃u∈AW e m,u.2.2=qY)(P:∀u∈AW e m,qLo<=u.2.2/\u.2.2<=qLo+3/\∀v<4,testBit O (4*(u.2.2-qLo).toNat+v)=Q)(n:testBit V (4*(e.2.2-qLo).toNat+B7 e.1 e.2.1)=Q)(i:∀v<4,testBit h (4*(qY-qLo).toNat+v)=Q):∃c b k,m=c++b/\AY G e c k/\AY G k b (q,s,f)/\k.2.2=qY/\testBit (DA S qR) (B7 q s)=Q:=by{obtain⟨c,b,k,rfl,x,U,l,_⟩:=Ho (λu:Cx=>u.2.2=qY) o w;have⟨j,g⟩:=Fn x P;have R:=JG (qLo:=qLo) a A x j n (l.symm▸i);have r:=JF (qLo:=qLo) a y U g R;exact⟨c,b,k,rfl,x,U,l,by rw[Ib t (E5 _ _)];simpa[z]using r⟩}
lemma LW[DecidableRel G]{qLo c:ℤ}{m b o n g:Nat}{f h:L}{tL:Ud (L×Nat)}{k:Ud c1_E}(q:KE qLo m b o c)(a:(bif Hx n g then Q else Dk (C4 (CV G)) m b o n tL)=Q)(i:testBit n (B7 f h)=Q)(r:testBit g (B7 f h)=Q->Go G f h c k)(j:Sublist (CN qLo tL) (Bh 0 k)):Go G f h c k:=by{cases e:Hx n g;{rw[e]at a;dsimp only[Dk]at a;cases l:beq n 0;{rw[l]at a;exact JE q j (KD a i)};{rw[Vh l]at i;simp at i}};exact r (KD e i)}
lemma MH[DecidableRel G](c:∀u,¬G u u)(a:Bx (CV G)=Q){y:L}{w0:Ud c1_E}
 (ay:AY G (K,K,0) w0 (K,y,0)) (Y:∀u∈AW (K,K,0) w0,-1<=u.2.2/\u.2.2<=1)
 (ae:∃u∈AW (K,K,0) w0,u.2.2≠0):Go G K y 0 w0:=by
 dsimp only[Bx]at a;set e:=C4 (CV G)
 have h3:testBit 3 (B7 K y)=Q:=by cases y<;>rfl
 have w:KE (-1) 1 2 1 0:=by decide
 split at a<;>[cases a;rename_i r12 hf1];split at a<;>[cases a;rename_i r01 hf2];obtain⟨aa,a⟩:=KG a
 split at a<;>[cases a;rename_i r01a hf3];split at a<;>[cases a;rename_i r02 hf4]
 obtain⟨aj,a⟩:=KG a;obtain⟨ag,a⟩:=KG a
 obtain⟨wa,wb,R,rfl,k,t,aE,ai⟩:=Ho (λu:Cx=>u.2.2≠0) ay ae
 have O:∀u∈AW (K,K,0) wa,u.2.2=0\/u=R:=λu s=>by by_cases he:u=R;exact Ae he;exact Uf (not_not.mp (ai u (Ky k s he)))
 have⟨_,f⟩:=Fn k Y;have ar:=f R (Di _ _)
 have j:∀(pos:L) (U r2:Nat),R.2.2=(if pos then 1 else -1) ->
  let m1:=if pos then 0x0FF0 else 0x00FF;let o:=if pos then 0x0F00 else 0x000F;let af:=if pos then 0x000F else 0x0F00
  let tS:=C8 (if pos then 0 else 1);let tL:=C8 (if pos then 2 else 3)
  let n:=land (DA r2 1) 3;let g:=bif beq n 0 then 0 else Dj e 1 2 1 n tS 11 1 (Ct tS)
  B8 (Bd m1 e) 10 16=T U->B8 (Bd m1 e) 10 (land U o)=T r2->Hx n g=Q ->
  (bif beq g 3||beq (land U o) 0 then Q else
   (match B8 (Bd 0x0FFF e) 14 (land U o)with
    | none=>K
    | some ra=>(match B8 (Bd 0x0FFF e) 14 (land ra af)with
     | none=>K
     | some rb=>let n':=land (DA rb 1) 3;bif Hx n' g then Q else Dk e 1 2 1 n' tL)))=Q->Go G K y 0 (wa++wb):=by
  intro pos U r2 b m1 o af tS tL n g aq as au m
  let P:ℤ := if pos then -1 else 1
  have ad:∀z:ℤ,-1<=z->z<=1->z≠P->-1<=z/\z<=-1+3/\∀v<4,testBit m1 (4*(z - -1).toNat+v)=Q:=λz V h2 S =>
   ⟨V,by omega,λv A=>by
    have x:(z - -1).toNat<3:=by omega
    have hne':(z - -1).toNat≠(if pos then 0 else 2):=by cases pos<;>simp[P]at S ⊢<;>omega
    generalize (z - -1).toNat=q at x hne' ⊢;revert q v A x hne';cases pos<;>decide⟩
  have ax:∀z:ℤ,-1<=z->z<=1->-1<=z/\z<=-1+3/\∀v<4,testBit 0x0FFF (4*(z - -1).toNat+v)=Q:=λz V h2 =>
   ⟨V,by omega,λv A=>by exact(by decide:∀q<3,∀v<4,testBit 0x0FFF (4*q+v)=Q) _ (by omega) v A⟩
  have ah:Sublist (CN (-1) tS) (Bh 0 (wa++wb)):=by
   rw[B6 k];cases pos<;>[exact Sublist.append (E4 k K 1 (-1) (by simp[Cm,b])) (E4 t Q 1 0 (by simp[Cm,b]));
    exact Sublist.append (E4 k Q 1 1 (by simp[Cm,b])) (E4 t K 1 0 (by simp[Cm,b]))]
  have l:testBit g (B7 K y)=Q->Go G K y 0 (wa++wb):=λhb=>by
   dsimp only[g]at hb;cases hz:beq n 0;swap;simp[hz]at hb;rw[hz]at hb;exact JE w ah hb
  have i:=JG (qLo:=-1) (nm:=o) c aq k (λu s=>by obtain h | rfl:=O u s<;>apply ad<;>(cases pos<;>simp[P]at b ⊢<;>omega))
   (by decide) (λv A=>by rw[b];revert v A;cases pos<;>decide)
  by_cases r:∃u∈AW R wb,u.2.2=P
  . have S:beq (land U o) 0=K:=by cases h:beq (land U o) 0;rfl;rw[Vh h]at i;simp at i
    cases X:beq g 3;swap;exact l (Vh X▸h3)
    rw[X,S]at m;simp only[U1,Vs]at m
    split at m<;>[cases m;rename_i ra hfc];split at m<;>[cases m;rename_i rb hfd]
    obtain⟨aG,aF,ub,rfl,V,h2,ab,ac⟩:=MG (qLo:=-1) (qY:=P) (qR:=1) c hfc hfd (by omega) rfl t r (λu s=>ax _ (f u s).1 (f u s).2) i (λv A=>by revert v A;cases pos<;>decide)
    exact LW w m (by simp[ac,h3]) l (by
     cases pos<;>[exact IG k V h2 K 1 (-1) Q 2 0 K 1 0 rfl (by simp[Cm,b,ab,P]);
      exact IG k V h2 Q 1 1 K 2 0 Q 1 0 rfl (by simp[Cm,b,ab,P])])
  . push Not at r
    exact l (KD au (by simp[n,h3,Ib (by omega:1<4) (E5 _ _)];simpa using JF (qLo:=-1) c as t (λu s=>ad _ (f u s).1 (f u s).2 (r u s)) i))
 rcases(by omega:R.2.2=1\/R.2.2=-1)with h|h;exact j Q r12 r01 h hf1 hf2 aa ag;exact j K r01a r02 h hf3 hf4 aj a
lemma MI[DecidableRel G](g:∀u,¬G u u)(pos:L)(al:(if pos then BE (CV G)else Bw (CV G))=Q)
 {t1 tp:L} {w0:Ud c1_E} (aN:AY G (K,K,0) w0 (t1,tp,if pos then 1 else -1))
 (ai:∀u∈AW (K,K,0) w0,(if pos then -1 else -2)<=u.2.2/\u.2.2<=(if pos then 2 else 1))
 (hA:∃u∈AW (K,K,0) w0,u.2.2=if pos then 2 else -2) (hB:∃u∈AW (K,K,0) w0,u.2.2=if pos then -1 else 1) :
 Go G t1 tp (if pos then 1 else -1) w0:=by
 set e:=C4 (CV G);let l:=B8 (Bd 0xFFFF e) 18
 let S:ℤ := if pos then 1 else -1;let qLo:ℤ := if pos then -1 else -2;let qA:ℤ := if pos then 2 else -2;let qB:ℤ := if pos then -1 else 1
 let q0:=if pos then 1 else 2;let qR:=if pos then 2 else 1;let m:=if pos then 16 else 256
 let ab:=if pos then 0xFFF0 else 0x0FFF;let Y:=if pos then 0x0FFF else 0xFFF0
 let j:=if pos then 0xF000 else 0x000F;let i:=if pos then 0x000F else 0xF000
 let c:=[(pos,qR)];let tA:=C8 (if pos then 4 else 6);let tB:=C8 (if pos then 5 else 7)
 have P:KE qLo q0 3 qR S:=by cases pos<;>decide
 have hchk':(match B8 (Bd ab e) 14 m with
  | none=>K | some r1=>(match l (land r1 j)with
  | none=>K | some r2=>(match l (land r2 i)with
  | none=>K | some r3=>(match B8 (Bd Y e) 14 m with
  | none=>K | some s1=>(match l (land s1 i)with
  | none=>K | some s2=>(match l (land s2 j)with
  | none=>K | some s3 =>
   let nA:=DA r3 qR;let nB:=DA s3 qR;let am:=lor nA nB;bif beq am 0 then Q else
   let g1:=Dj e q0 3 qR am c 11 1 (Ct c)
   bif !(bif Hx nA g1 then Q else Dk e q0 3 qR nA tA)then K else bif Hx nB g1 then Q else Dk e q0 3 qR nB tB))))))=Q:=by cases pos<;>exact al
 split at hchk'<;>[cases hchk';rename_i r1 hf1];split at hchk'<;>[cases hchk';rename_i r2 hf2];split at hchk'<;>[cases hchk';rename_i r3 hf3]
 split at hchk'<;>[cases hchk';rename_i s1 hf4];split at hchk'<;>[cases hchk';rename_i s2 hf5];split at hchk'<;>[cases hchk';rename_i s3 hf6]
 have aD:∀u∈AW (K,K,0) w0,qLo<=u.2.2/\u.2.2<=qLo+3:=λu k=>by have:=ai u k;cases pos<;>simp[qLo]at this ⊢<;>omega
 have aI:∀z:ℤ,qLo<=z->z<=qLo+3->qLo<=z/\z<=qLo+3/\∀v<4,testBit 0xFFFF (4*(z-qLo).toNat+v)=Q:=λz A y =>
  ⟨A,y,λv U=>by exact(by decide:∀q<4,∀v<4,testBit 0xFFFF (4*q+v)=Q) _ (by omega) v U⟩
 obtain⟨wa,wb,ua,rfl,f,X,az,R⟩:=Ho (λu:Cx=>u.2.2=qA\/u.2.2=qB) aN (let⟨u,k,h⟩:=hA;⟨u,k,Uf h⟩)
 have⟨V,t⟩:=Fn f aD
 have s:Sublist (CN qLo c) (Bh 0 (wa++wb)):=by
  cases pos<;>[simpa[CN,c,qLo,qR,GY]using E4 (Cl f X) K 1 (-1) (by simp[Cm]);
   simpa[CN,c,qLo,qR,GY]using E4 (Cl f X) Q 1 1 (by simp[Cm])]
 have o:∀(a:L) (r1' r2' r3':Nat),ua.2.2=(if a then qA else qB) ->
  B8 (Bd (if a then ab else Y) e) 14 m=T r1'->l (land r1' (if a then j else i))=T r2' ->
  l (land r2' (if a then i else j))=T r3'->(r3'=if a then r3 else s3)->Go G t1 tp S (wa++wb):=by
  intro a r1' r2' r3' b av ax aF r
  let qX:=if a then qA else qB;let qY:=if a then qB else qA;let tX:=if a then tA else tB
  have w:∀u∈(AW (K,K,0) wa).dropLast,u.2.2≠qY:=λu k h=>by cases a;exact R u k (Uf h);exact R u k (Ae h)
  have aw:∃u∈AW ua wb,u.2.2=qY:=by
   obtain⟨u,k,aa⟩:=(by cases a;exact hA;exact hB:∃u∈AW (K,K,0) (wa++wb),u.2.2=qY)
   obtain A|y:=(BQ f).mp k
   . exact Vx aa (w u (Ky f A λhe=>(by cases pos<;>cases a<;>decide:qX≠qY) (b.symm.trans (he▸aa))))
   . exact⟨u,y,aa⟩
  have aj:∀z:ℤ,qLo<=z->z<=qLo+3->z≠qY->qLo<=z/\z<=qLo+3/\∀v<4,testBit (if a then ab else Y) (4*(z-qLo).toNat+v)=Q:=λz h1' h2' aJ =>
   ⟨h1',h2',λv U=>by
    have O:(z-qLo).toNat<4:=by omega
    have hne':(z-qLo).toNat≠(if a==pos then 0 else 3):=by cases pos<;>cases a<;>simp[qLo,qY,qA,qB]at h1' h2' aJ ⊢<;>omega
    generalize (z-qLo).toNat=q at O hne' ⊢;revert q v U O hne';cases pos<;>cases a<;>decide⟩
  have aE:=JG (qLo:=qLo) (nm:=if a then j else i) g av f
   (λu k=>by have h0:=V u k;by_cases he:u=ua;subst he;exact aj _ h0.1 h0.2 (b.symm▸(by cases pos<;>cases a<;>decide:qX≠qY));exact aj _ h0.1 h0.2 (w u (Ky f k he)))
   (by cases pos<;>decide) (λv U=>by rw[b];revert v U;cases pos<;>cases a<;>decide)
  obtain⟨aW,aS,ub,rfl,A,y,n,x⟩:=MG (qLo:=qLo) (qY:=qY) (qR:=qR) g ax aF (by cases pos<;>decide) (by cases pos<;>decide) X aw (λu k=>aI _ (t u k).1 (t u k).2) aE (λv U=>by revert v U;cases pos<;>cases a<;>decide)
  have hz:beq (lor (DA r3 qR) (DA s3 qR)) 0=K:=by
   cases h:beq (lor (DA r3 qR) (DA s3 qR)) 0;rfl
   have:=Vw (testBit · (B7 t1 tp)) (Vh h);rw[r]at x;cases a<;>simp at x<;>simp[x]at this
  dsimp only at hchk';rw[hz]at hchk';simp only[Vs]at hchk';obtain⟨ak,ah⟩:=KG hchk'
  exact LW (tL:=tX) P (by cases a<;>[exact ah;exact ak]) (r▸x) (λhg=>JE P s hg) (by
   cases pos<;>cases a<;>dsimp only[qLo,tX,tA,tB,qA,qB,qX,qY,S]at b n y ⊢
   . exact IG f A y Q 1 1 K 3 0 Q 1 (-1) rfl (by simp[Cm,b,n])
   . exact IG f A y K 2 (-1) Q 3 (-1) K 2 0 rfl (by simp[Cm,b,n])
   . exact IG f A y K 1 (-1) Q 3 0 K 1 1 rfl (by simp[Cm,b,n])
   . exact IG f A y Q 2 1 K 3 1 Q 2 0 rfl (by simp[Cm,b,n]))
 obtain h|h:=az;exact o Q r1 r2 r3 h hf1 hf2 hf3 rfl;exact o K s1 s2 s3 h hf4 hf5 hf6 rfl
end c1_S3
def AS(f:Nat->L):Nat->Nat->L
 | 0,i=>f i | d+1,i=>AS f d (Nat.mul 2 i)&&AS f d (add (Nat.mul 2 i) 1)
lemma BC{f:Nat->L}:∀{d i k:Nat},
 AS f d i=Q->i*2 ^ d<=k->k<(i+1)*2 ^ d->f k=Q
 | 0,i,k,h,h1,h2=>by rwa[show k=i by simp at h1 h2;omega]
 | d+1,i,k,h,h1,h2=>by
  dsimp only[AS]at h;rw[Uw]at h
  rw[show 2 ^ (d+1)=2*2 ^ d by rw[Nat.pow_succ,Nat.mul_comm]]at h1 h2
  by_cases a:k<(2*i+1)*2 ^ d
  . exact BC h.1 (by change(2*i)*2 ^ d<=k;linarith) a
  . exact BC h.2 (by change(2*i+1)*2 ^ d<=k;omega) (by change k<(2*i+1+1)*2 ^ d;linarith)
lemma MJ(aP:∀g<4096,Bx g=true)(aM:∀g<4096,BE g=true)(am:∀g<4096,Bw g=true){e:FG}(o:∀u,¬e u u){A U:L}{i pA pB aC bC:ℤ}{need1:L}(hR:i=-1\/i=0\/i=1){w0:Ud c1_E}(aO:AY e (false,false,0) w0 (A,U,i))(ac:(Br pA pB 0 (0,0) w0).1<=aC/\(Br pA pB 0 (0,0) w0).2<=bC)(ag:need1=true->DF (false,false,0) w0):∃w,w.length<=11/\AY e (false,false,0) w (A,U,i)/\(Br pA pB 0 (0,0) w).1<=aC/\(Br pA pB 0 (0,0) w).2<=bC/\(need1=true->DF (false,false,0) w):=by{classical have ak:∃k,∃w,w.length=k/\AY e (false,false,0) w (A,U,i)/\(Br pA pB 0 (0,0) w).1<=aC/\(Br pA pB 0 (0,0) w).2<=bC/\(need1=true->DF (false,false,0) w):=⟨w0.length,w0,rfl,aO,ac.1,ac.2,ag⟩;obtain⟨w,ap,hw,X,V,ad⟩:=Nat.find_spec ak;have y:Kv e (false,false,0) (A,U,i) pA pB aC bC (λw'=>need1=true->DF (false,false,0) w') w := ⟨X,V,λw' hw' ha hb m=>ap▸Nat.find_min' ak ⟨w',rfl,hw',ha,hb,m⟩⟩;have q:∀v∈AW (false,false,0) w,min 0 i-1<=v.2.2/\v.2.2<=max 0 i+1:=by{have aD:=LP (vis:=true) hw y;have O:=Ia pA pB 0 (0,0) w;simp only[neg_zero]at O;have aB:=LP (vis:=false) (pA:=pB) (pB:=pA) (aC:=bC) (bC:=aC) (need1:=need1) (by simpa[Dx]using LQ hw) ⟨by rw[O];exact V,by rw[O];exact X,λw' hw' ha hb m=>by{have hw'':AY e (false,false,0) (w'.map GX) (A,U,i):=by{simpa[Dx,show JB (JB e)=e from funext λ⟨_,_⟩=>funext λ⟨_,_⟩=>by simp[JB]]using LQ hw'};have hgr'':=Ia pB pA 0 (0,0) w';simp only[neg_zero]at hgr'';simpa using y.2.2 _ hw'' (by rw[hgr''];exact hb) (by rw[hgr''];exact ha) λhn=>by{obtain⟨u,hu,aG⟩:=m hn;have G:=JC (true,false,0) w';simp only[Dx,UW,neg_zero]at G;exact⟨Dx u,G▸mem_map.mpr ⟨u,hu,rfl⟩,by simp[Dx,aG]⟩}}⟩;intro v m;refine⟨?_,aD v m⟩;have G:=JC (false,false,0) w;simp only[Dx,UX,neg_zero]at G;have:=aB (Dx v) (G▸mem_map.mpr ⟨v,m,rfl⟩);simp only[Dx]at this;omega};have aa:Go e A U i w->w.length<=11:=λ⟨w',hl,hw',hd,hv'⟩=>by{have hm:=Kw pA pB hd (a1:=0) (a2:=0) (b1:=0) (b2:=0) le_rfl le_rfl;exact le_trans (y.2.2 w' hw' (hm.1.trans X) (hm.2.trans V) (λ_=>hv')) hl};have f:∀{s' t':Cx}{ww}(Y:Ue ℤ),AY e s' ww t'->(∀v∈AW s' ww,v.2.2∈Y)->(∀w1 w2 w3 v,ww=w1++w2++w3->w2≠[]->AY e s' w1 v->AY e v w2 v->AY e v w3 t'->False)->ww.length+1<=4*Y.card:=λ{s' _ ww} Y hw' aj aL=>by{have aI:(AW s' ww).Nodup:=by{by_contra hd;obtain⟨a,b,c,v,n,z,r,h4,h5⟩:=MR hw' hd;exact aL a b c v n z r h4 h5};have h:=UG (λv m=>by simp[aj v (mem_toFinset.mp m)]:(AW s' ww).toFinset⊆univ ×ˢ (univ ×ˢ Y));rw[toFinset_card_of_nodup aI,MF]at h;simp at h;omega};have s:∀q1 q2 q3:ℤ,(∀{w1 w2 w3 u},w=w1++w2++w3->AY e (false,false,0) w1 u->AY e u w2 u->AY e u w3 (A,U,i)->need1=true->DF (false,false,0) (w1++w3))->(∀v∈AW (false,false,0) w,v.2.2=q1\/v.2.2=q2\/v.2.2=q3)->w.length<=11:=λq1 q2 q3 az r=>by{have hc:({q1,q2,q3}:Ue ℤ).card<=3:=(Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1);have:=f {q1,q2,q3} hw (λv m=>by simpa using r v m) λ_ _ _ _ x S n z h3'=>H9 y x S n z h3' (az x n z h3');omega};(have ab:∀(pos:L),i=(if pos then 1 else -1)->w.length<=11:=λpos aN=>by{subst aN;have P:∀w',AY e (false,false,0) w' (A,U,if pos then 1 else -1)->DF (false,false,0) w':=λw' hw'=>by{cases pos;{obtain⟨wa,_,l,rfl,j,_,_⟩:=HS false (-1) hw' (by simp) (by simp);exact⟨(true,l,0),(BQ j).mpr (Uf (IF j)),rfl⟩};{obtain⟨wa,_,l,rfl,j,_,_⟩:=HS true 1 hw' (by simp) (by simp);exact⟨(true,l,1),(BQ j).mpr (Ae (mem_cons_of_mem _ (Di _ _))),rfl⟩}};by_cases hA:∃u∈AW (false,false,0) w,u.2.2=if pos then 2 else -2;({by_cases hB:∃u∈AW (false,false,0) w,u.2.2=if pos then -1 else 1;({exact aa (MI o pos (by cases pos;exact am _ (KB e);exact aM _ (KB e)) hw (λu hu=>by have:=q u hu;cases pos<;>simp at this ⊢<;>omega) hA hB)});{push Not at hB;exact s 0 (if pos then 1 else -1) (if pos then 2 else -2) (λ_ n _ r _=>P _ (Cl n r)) (λv m=>by have n:=q v m;have z:=hB v m;cases pos<;>simp at n z ⊢<;>omega)}});{push Not at hA;exact s (-1) 0 1 (λ_ n _ r _=>P _ (Cl n r)) (λv m=>by have n:=q v m;have z:=hA v m;cases pos<;>simp at n z ⊢<;>omega)}});refine⟨w,?_,hw,X,V,ad⟩;obtain h|rfl|h:=hR;exact ab false h;({by_cases t:need1=false\/A=true;{exact s (-1) 0 1 (λ_ n _ r hn=>t.elim (λh=>by rw[h]at hn;cases hn) λh=>⟨(true,U,0),h▸IF (Cl n r),rfl⟩) (λv m=>by have:=q v m;omega)};{(have ah:need1=true:=by{cases need1<;>simp at t ⊢});(have aF:A=false:=by{cases A<;>simp at t ⊢});subst ah;subst aF;by_cases R:∃u∈AW (false,false,0) w,u.2.2≠0;{exact aa (MH o (aP _ (KB e)) hw (λu hu=>by have:=q u hu;omega) R)};{push Not at R;obtain⟨wa,wb,u,rfl,j,ao,an,_⟩:=Ho (λu:Cx=>u.1=true) hw (ad rfl);have⟨ay,av⟩:=Fn j R;have aw:=f {0} j (λv m=>by simp[ay v m]) λ_ _ _ _ x S n z r=>H9 y (by rw[x];simp[append_assoc]) S n z (Cl r ao) λ_ => ⟨u,(BQ n).mpr (Ae ((BQ r).mpr (Uf (IF r)))),an⟩;have aE:=f {0} ao (λv m=>by simp[av v m]) λ_ _ _ _ x S n z r=>H9 y (by rw[x];simp[append_assoc]) S (Cl j n) z r λ_ => ⟨u,(BQ (Cl j n)).mpr (Uf ((BQ j).mpr (Uf (IF j)))),an⟩;simp only[Finset.card_singleton,length_append]at aw aE ⊢;omega}}});exact ab true h}
end c1_Strip
section c1_Lift
open Finset Function
section c1_L1
variable {n : ℕ}
def A4(S:Ub n)(l:Ua n):ℕ := (S.filter (λj=>l j)).card
abbrev Dy(A B:Ue (Fin n))(l:Fin n->L):ℤ := (A4 A l:ℤ)-(A4 B l:ℤ)
abbrev FH(PA OA PB OB:Ue (Fin n))(l:Fin n->L)(q a b:ℤ):Prop:=(A4 OA l:ℤ)=a/\(A4 OB l:ℤ)=b/\Dy (PA∪OA) (PB∪OB) l=q/\(A4 PA l=0\/A4 PB l=0)
lemma KH{α : Type}[DecidableEq α](S:Ue α)(P:α->Prop)[DecidablePred P] :
 S.filter P∪S.filter (λx=>¬P x)=S/\Disjoint (S.filter P) (S.filter (λx=>¬P x)) :=
 ⟨by ext x;simp only[mem_union,mem_filter];by_cases h:P x<;>simp[h],disjoint_filter.mpr λ_ _ a b=>b a⟩
lemma Cy{S:Ub n}{l:Ua n}{j:Fin n}(a:j∉S)(b:L):A4 S (update l j b)=A4 S l :=
 Vw card (filter_congr λ_ c=>by simp[update_of_ne (λh=>a (h▸c):_≠j)])
lemma Id{S a:Ub n}(h:Disjoint S a)(l:Ua n):A4 (S∪a) l=A4 S l+A4 a l:=by{simp only[A4,filter_union,UE (h.mono (UN _ _) (UN _ _))]}
lemma II{S:Ub n}{l:Ua n}{j:Fin n}{b:L}(f:j∈S)(e:l j=b):(A4 S (update l j (!b)):ℤ)=(A4 S l:ℤ)+if b then -1 else 1:=by{(have a:∀{l':Ua n},l' j=false->A4 S (update l' j true)=A4 S l'+1:=λ{l'} hl'=>by{rw[A4,show S.filter (λx=>update l' j true x)=insert j (S.filter (λx=>l' x)) from by ext x;by_cases c:x=j<;>simp[c,f,hl'],UD (by simp[hl'])];rfl});cases b;{have:=a e;simp;omega};{have:=a (l':=update l j false) (by simp);rw[show update (update l j false) j true=l from funext λx=>by by_cases c:x=j<;>simp[c,e]]at this;simp;omega}}
lemma MK(S:Ub n)(f g:Ua n):(A4 S g:ℤ)-(A4 S f:ℤ)=((S.filter (λj=>!f j&&g j)).card:ℤ)-((S.filter (λj=>f j&&!g j)).card:ℤ):=by{(have a:∀p q:Ua n,A4 S p=(S.filter (λj=>p j&&q j)).card+(S.filter (λj=>p j&&!q j)).card:=λp q=>by{(rw[<-UE (disjoint_filter.mpr λj _ b c=>by cases q j<;>simp_all)]);exact Vw card (by ext j;simp only[mem_filter,mem_union];cases p j<;>cases q j<;>simp)});have b:=a g f;have c:=a f g;rw[show S.filter (λj=>g j&&f j)=S.filter (λj=>f j&&g j) from filter_congr λ_ _=>by rw[Bool.and_comm],show S.filter (λj=>g j&&!f j)=S.filter (λj=>!f j&&g j) from filter_congr λ_ _=>by rw[Bool.and_comm]]at b;omega}
lemma ML{c:Z n}{p:Fin n}(g s f t:Ub n)(ag:p∉(g∪s)∪(f∪t))(au:Disjoint g s)(aE:Disjoint f t)(X:Disjoint (g∪s) (f∪t))(Y:∀j∈g,c j Ab Aa/\c j Aa Ab)(al:∀j∈s,c j Ab Aa)(ac:∀j∈f,c j Ui Ac/\c j Ac Ui)(am:∀j∈t,c j Ui Ac){u1 up:L}{qf:ℤ}{w:Ud c1_E}:∀{st:Uh n}{q a b:ℤ},AY (c p) (st.1,st.2 p,q) w (u1,up,qf)->(Br g.card f.card q (a,b) w).1<=s.card->(Br g.card f.card q (a,b) w).2<=t.card->FH g s f t st.2 q a b->∃tr G,tr.length=w.length/\H c st tr (u1,G)/\G p=up/\(∀j≠p,j∉(g∪s)∪(f∪t)->G j=st.2 j)/\FH g s f t G qf (Br g.card f.card q (a,b) w).1 (Br g.card f.card q (a,b) w).2:=by{(have ad:∀(o y A O:Ub n)(_:p∉(o∪y)∪(A∪O))(_:Disjoint o y)(_:Disjoint A O)(_:Disjoint (o∪y) (A∪O))(s1:L),(∀j∈o,c j (s1,false) (!s1,true))->(∀j∈y,c j (s1,false) (!s1,true))->(∀j∈A,c j (s1,true) (!s1,false))->∀{l:Ua n}{q a b:ℤ},FH o y A O l q a b->max a (b+(q+1)-o.card)<=y.card->∃j l1 l2,j≠p/\l j=l1/\c j (s1,l1) (!s1,l2)/\j∈(o∪y)∪(A∪O)/\FH o y A O (update l j l2) (q+1) (max a (b+(q+1)-o.card)) b:=by{intro o y A O hp' aD av ab s1 aJ aP aK l q a b ⟨aX,V,hq,U⟩ aV;have ae:∀{z:Ub n},A4 z l<z.card->∃j∈z,l j=false:=λ{z} h=>by{by_contra ha;push Not at ha;have:=UG (λj i=>Ul.mpr ⟨i,by cases hl:l j;exact Vx hl (ha j i);rfl⟩:z⊆z.filter (λj=>l j));dsimp only[A4]at h;omega};have aL:A4 o l<=o.card:=UF o _;have aZ:(A4 o l:ℤ)+A4 y l-(A4 A l+A4 O l)=q:=by{dsimp only[Dy]at hq;rw[Id aD,Id av]at hq;push_cast at hq;omega};by_cases h2:0<A4 A l;({obtain⟨j,i⟩:=Uu.mp h2;obtain⟨af,e⟩:=Ul.mp i;have R:j∈A∪O:=UH _ af;have r:=UA.mp ab R;have h1:=II R e;exact⟨j,true,false,λh=>hp' (h▸UI _ R),e,aK j af,UI _ R,by rw[Cy (λh=>r (UI _ h))];obtain h | h:=U<;>omega,by rw[Cy (UB.mp av af)];exact V,by dsimp only[Dy]at hq ⊢;rw[Cy r];simp at h1;omega,Uf (by rw[Cy (λh=>r (UH _ h))];obtain h | h:=U<;>omega)⟩});{have hA:∃j∈o∪y,l j=false/\c j (s1,false) (!s1,true)/\(A4 y (update l j true):ℤ)=max a (b+(q+1)-o.card):=by{by_cases h1:A4 o l<o.card;{obtain⟨j,i,e⟩:=ae h1;exact⟨j,UH _ i,e,aJ j i,by rw[Cy (UB.mp aD i)];omega⟩};{obtain⟨j,i,e⟩:=ae (by omega:A4 y l<y.card);have hu:=II i e;exact⟨j,UI _ i,e,aP j i,by simp at hu;omega⟩}};obtain⟨j,S,e,hU,hO1'⟩:=hA;have r:=UB.mp ab S;have hu:=II S e;exact⟨j,false,true,λh=>hp' (h▸UH _ S),e,hU,UH _ S,hO1',by rw[Cy (λh=>r (UI _ h))];exact V,by dsimp only[Dy]at hq ⊢;rw[Cy r];simp at hu;omega,Ae (by rw[Cy (λh=>r (UH _ h))];omega)⟩}});induction w with| nil=>{intro⟨s1,l⟩ _ _ _ hw _ _ hi;obtain⟨rfl,hw'⟩:=Vz hw;obtain⟨rfl,rfl⟩:=Vz hw';exact⟨[],l,rfl,rfl,rfl,λ_ _ _=>rfl,hi⟩} | cons x xs ih=>{intro st q a b ⟨hx,aB⟩ ai P hi;have v:∀(m:VH n)(q' a' b':ℤ),st.1=m.s1->st.2 m.tid=m.l1->c m.tid (m.s1,m.l1) (m.s2,m.l2)->Bp (st.1,st.2 p,q) x=((Ag st m).1,(Ag st m).2 p,q')->Br g.card f.card q (a,b) (x::xs)=Br g.card f.card q' (a',b') xs->FH g s f t (Ag st m).2 q' a' b'->(m.tid=p\/m.tid∈(g∪s)∪(f∪t))->∃tr G,tr.length=(x::xs).length/\H c st tr (u1,G)/\G p=up/\(∀j≠p,j∉(g∪s)∪(f∪t)->G j=st.2 j)/\FH g s f t G qf (Br g.card f.card q (a,b) (x::xs)).1 (Br g.card f.card q (a,b) (x::xs)).2:=λm q' a' b' aO aU hU aA az hi' aw=>by{rw[aA]at aB;rw[az]at ai P;obtain⟨tr,G,aF,aN,ay,ao,aQ⟩:=ih aB ai P hi';exact⟨m::tr,G,by simp[aF],⟨aO,aU,hU,aN⟩,ay,λk ax hk=>by{rw[ao k ax hk];simp[Ag,update_of_ne (λh=>aw.elim (λhm=>ax (h.trans hm)) (λhm=>hk (h▸hm)))]},az.symm▸aQ⟩};cases x with| p s2 l2=>{have an:p∉g∪s:=λh=>ag (UH _ h);have aq:p∉f∪t:=λh=>ag (UI _ h);exact v ⟨p,st.1,st.2 p,s2,l2⟩ q a b rfl rfl hx (by simp[Bp,Ag]) rfl (by simpa[FH,Dy,Ag,Cy an,Cy aq,Cy (λh=>an (UH _ h)),Cy (λh=>an (UI _ h)),Cy (λh=>aq (UH _ h)),Cy (λh=>aq (UI _ h))]using hi) (Uf rfl)} | u=>{have ar:=Kx g.card f.card (q+1) (max a (b+(q+1)-g.card),b) xs;obtain⟨j,l1,l2,ah,e,hU,hm,hi'⟩:=ad g s f t ag au aE X false (λj i=>(Y j i).1) al (λj i=>(ac j i).2) hi (ar.1.trans ai);exact v ⟨j,false,l1,true,l2⟩ (q+1) _ b hx e hU (by simp[Bp,Ag,update_of_ne (Vo ah)]) rfl hi' (Ae hm)} | d=>{have ar:=Kx g.card f.card (q-1) (a,max b (a-(q-1)-f.card)) xs;obtain⟨j,l1,l2,ah,e,hU,hm,h1,h2,h3,h4⟩:=ad f t g s (by rwa[union_comm]) aE au X.symm true (λj i=>(ac j i).1) am (λj i=>(Y j i).2) (q:=-q) ⟨hi.2.1,hi.1,by have:=hi.2.2.1;dsimp only[Dy]at this ⊢;omega,hi.2.2.2.symm⟩ (by simp only[Br,Bh,Dw]at P;have:=ar.2.trans P;omega);exact v ⟨j,true,l1,false,l2⟩ (q-1) a (max b (a-(q-1)-f.card)) hx e hU (by simp[Bp,Ag,update_of_ne (Vo ah)]) rfl ⟨h2,by dsimp only[Ag];omega,by dsimp only[Dy,Ag]at h3 ⊢;omega,h4.symm⟩ (Ae (by rwa[union_comm]))}}}
end c1_L1
lemma FA{n:ℕ}(hn:5<=n){P:Z n}{s0 t:Uh n}{tr:VI n}(o:An P s0 t tr)(a3:s0.1=false)(G:s0.2=D){p:Fin n}(bZ:AO (J tr p) false)(co:AO (J tr p) true)(ao:∀j≠p,¬AO (J tr j) false/\¬AO (J tr j) true)(ds:∀g<4096,Bx g=true)(dd:∀g<4096,BE g=true)(cx:∀g<4096,Bw g=true):tr.length<=3*n:=by{classical let e:=J tr;have bH:=Be o.1;have a8:=Ap o.1;have bG:∀i u,¬e i u u:=λ_ _ ⟨_,hm,_,x,R⟩=>BP o hm (x.trans R.symm);let af:=univ.erase p;let nf j:=∀u v,e j u v->u.1=v.1;let A0:=af.filter (λj=>e j Ab Aa);let B0:=af.filter (λj=>e j Ui Ac);let V:=A0∪B0;let S0:=af.filter (λj=>nf j/\t.2 j=true/\e j Ab Ac);let S1:=af.filter (λj=>nf j/\t.2 j=true/\¬e j Ab Ac/\e j Ui Aa);let A:=A0.filter (λj=>t.2 j);let B:=B0.filter (λj=>t.2 j);let O:=S0∪S1∪A∪B;have bk j (S:j∈af):=GI o (by rw[G]) (ao j (Um.mp S).1).1 (ao j (Um.mp S).1).2;(have aa:∀(d:L) j,j∈af->e j (d,false) (!d,true)->(∀u v,e j u v->(u=(d,false)/\v=(!d,true))\/(u=(!d,true)/\v=(d,false)))/\(¬e j (!d,true) (d,false)->t.2 j=true):=λd j S h0=>by{cases d<;>obtain al|⟨_,x,R⟩|⟨_,x,R⟩:=bk j S<;>first|exact⟨x,R⟩|exact Vx (al _ _ h0) (by decide)|exact Vx (x _ _ h0) (by simp)});have r:Disjoint A0 B0:=disjoint_filter.mpr λj S x R=>Vx ((aa false j S x).1 _ _ R) (by simp);have ac:∀{j},nf j->j∉V:=λal hm=>(Un.mp hm).elim (λh=>Vx (al _ _ (Ul.mp h).2) (by decide)) (λh=>Vx (al _ _ (Ul.mp h).2) (by decide));have X:Disjoint S0 S1:=disjoint_filter.mpr λ_ _ x R=>R.2.2.1 x.2.2;have aP:Disjoint S0 V:=UB.mpr λ_ h=>ac (Ul.mp h).2.1;have aB:Disjoint S1 V:=UB.mpr λ_ h=>ac (Ul.mp h).2.1;have bc:A⊆V:=(UN _ _).trans UK;have bb:B⊆V:=(UN _ _).trans UL;have av:=aP.mono_right bc;have ax:=aP.mono_right bb;have aw:=aB.mono_right bc;have as:=aB.mono_right bb;have au:Disjoint A B:=r.mono (UN _ _) (UN _ _);(have ai:O=af.filter (λi=>decide (false≠t.2 i)):=by{ext j;simp only[O,S0,S1,A,B,A0,B0,mem_union,mem_filter];constructor;({rintro(((⟨h,_,ht,_⟩|⟨h,_,ht,_,_⟩)|⟨⟨h,_⟩,ht⟩)|⟨⟨h,_⟩,ht⟩)<;>exact⟨h,by simp[ht]⟩});{(rintro⟨hW,bF⟩;have aD:t.2 j=true:=by{cases h:t.2 j<;>simp_all});obtain al|⟨h0,_⟩|⟨h0,_⟩:=bk j hW;{have cI:=AM a8 j;rw[G]at cI;obtain⟨s1,s2,hU⟩:=AK cI (by simp[aD]);have:=al _ _ hU;subst this;by_cases h0:e j Ab Ac;exact Uf (Uf (Uf ⟨hW,al,aD,h0⟩));{cases s1;exact Vx (by simpa[aD]using hU) h0;exact Uf (Uf (Ae ⟨hW,al,aD,h0,by simpa[aD]using hU⟩))}};exact Uf (Ae ⟨⟨hW,h0⟩,aD⟩);exact Ae ⟨⟨hW,h0⟩,aD⟩}});have ag:∀i∈S0,e i Ab (false,t.2 i):=λ_ hi=>by{have⟨_,_,ht,hU⟩:=Ul.mp hi;rwa[ht]};have ad:∀i∈S1,e i Ui (true,t.2 i):=λ_ hi=>by{have⟨_,_,ht,_,hU⟩:=Ul.mp hi;rwa[ht]};(have bw:∀(d:L) i,i∈(if d then B else A)->e i (d,false) (!d,t.2 i)/\¬e i Ab (false,t.2 i)/\¬e i Ui (true,t.2 i)/\¬e i (!d,false) (d,t.2 i):=λd i hi=>by{(cases d<;>simp only[↓reduceIte,UV]at hi ⊢);all_goals obtain⟨h,ht⟩:=Ul.mp hi;obtain⟨hW,h0⟩:=Ul.mp h;have hr:=(aa _ i hW h0).1;rw[ht];exact⟨h0,λh=>by simpa using hr _ _ h,λh=>by simpa using hr _ _ h,λh=>by simpa using hr _ _ h⟩});have bm:=bw false;have bi:=bw true;simp only[↓reduceIte,UV,UX,UW]at bm bi;let br:=λi hi=>(bm i hi).1;let bs:=λi hi=>(bi i hi).1;have bo:s0=(false,D):=Vm a3 G;by_cases bJ:A.card+2<=B.card\/B.card+2<=A.card;({by_cases y:(∃a,Ak (e p) false a)\/(∃a,Ak (e p) true a);{obtain bj|bp:=bJ;{obtain⟨a0,cQ⟩|ae:=bZ;{by_cases a6:∃a,Ai (e p) false a;{obtain⟨a,ha⟩:=a6;exact Eb hn o G ha X av ax aw as au ai ag ad br bi (Ae ⟨bj,a3,λj U aI=>(ao j U).1 (Ae aI)⟩)};{push Not at a6;exact Ec hn o G (cQ.elim (λx=>Vx x (a6 a0)) id) (λj U aI=>(ao j U).1 (Ae aI)) X av ax aw as au ai ag ad br bi (Uf bj)}};exact EM hn o G ae co y X av ax aw as au ai ag ad br bs (Uf bj)};{obtain⟨a1,cN⟩|ap:=co;{by_cases a6:∃a,Ai (e p) true a;{obtain⟨a,ha⟩:=a6;exact Dh hn o a3 G ha (λj U aI=>(ao j U).2 (Ae aI)) (Uf bZ) X av ax aw as au ai ag ad bm bs bp};{push Not at a6;exact CU hn o G (cN.elim (λx=>Vx x (a6 a1)) id) (λj U aI=>(ao j U).2 (Ae aI)) X av ax aw as au ai ag ad bm bs bp}};exact Df hn o G ap bZ y X av ax aw as au ai ag ad br bs (Uf bp)}};{push Not at y;have ae:Af (e p) false:=bZ.elim (λ⟨a,h⟩=>Vx h (y.1 a)) id;have ap:Af (e p) true:=co.elim (λ⟨a,h⟩=>Vx h (y.2 a)) id;(have b1:∀u v,e p u v->(u.1 !=u.2)=(v.1 !=v.2):=λ⟨u1,u2⟩ ⟨v1,v2⟩ hU=>by{(cases u1<;>cases u2<;>cases v1<;>cases v2<;>try rfl);exact Vx (Ae (Uf ⟨hU,ae.2⟩)) (y.1 false);exact Vx (Uf hU) (y.1 false);exact Vx (Ae (Uf ⟨hU,ae.1⟩)) (y.1 true);exact Vx (Uf hU) (y.1 true);exact Vx (Uf hU) (y.2 false);exact Vx (Ae (Uf ⟨hU,ap.2⟩)) (y.2 false);exact Vx (Uf hU) (y.2 true);exact Vx (Ae (Uf ⟨hU,ap.1⟩)) (y.2 true)});let bY (s:Uh n):=(s.1 !=s.2 p) !=decide (A4 V s.2 % 2=1);(have ct:∀{a b:ℕ}{c:L},(b:ℤ)=a+(if c then -1 else 1)->decide (b % 2=1)=!decide (a % 2=1):=λ{a _ c} h=>by{cases c<;>by_cases x:a % 2=1<;>simp[x]at h ⊢<;>omega});(have cv:∀{s1 s2:Uh n}{tr':VI n},H e s1 tr' s2->bY s1=bY s2:=by{intro s1 s2 tr' htr';induction tr' generalizing s1 with| nil=>{exact htr'▸rfl} | cons m _ ih=>{obtain⟨aA,aj,aQ,a7⟩:=htr';rw[<-ih a7];dsimp only[bY,Ag];by_cases ar:m.tid=p;{have cm:s1.2 p=m.l1:=ar▸aj;rw[Cy (by rw[ar];simp[V,A0,B0,af]),ar,update_self,aA,cm];exact Vw (· !=_) (b1 _ _ (ar▸aQ))};{have be:m.tid∈af:=Um.mpr ⟨ar,Uo _⟩;rw[Uv (Vo ar)];obtain al|⟨h0,h',_⟩|⟨h0,h',_⟩:=bk m.tid be;{rw[Cy (ac al),aA,show m.s1=m.s2 from al _ _ aQ]};all_goals {have da:m.tid∈V:=by{simp only[V,A0,B0,mem_union,mem_filter];first|exact Uf ⟨be,h0⟩|exact Ae ⟨be,h0⟩};(have bf:m.s1=!m.s2/\m.l2=!m.l1:=by{obtain⟨x,R⟩|⟨x,R⟩:=h' _ _ aQ<;>simp only[Vn]at x R<;>simp[x,R]});rw[aA,bf.1,bf.2,ct (II da aj)];cases m.s2<;>cases s1.2 p<;>cases decide (A4 V s1.2 % 2=1)<;>rfl}}}});have bU:(t.1 !=t.2 p)=decide ((A.card+B.card) % 2=1):=by{have h:=cv a8;dsimp only[bY]at h;rw[show A4 V s0.2=0 by simp[A4,G],show A4 V t.2=A.card+B.card from Id r t.2,a3,G]at h;exact(by decide:∀a b:L,false=(a !=b)->a=b) _ _ h};have aE:p∉O:=by{rw[ai];simp[af]};have cV:(S0∪S1∪A∪B).card<=n-1:=by{change O.card<=_;rw[ai];exact(UF _ _).trans (by rw[Uq (Uo p),Us,Vl])};let f:=Ad O t.2 (D);(have b2:∀{d:L}(hd:Af (e p) d) ah k,ah.length<=2*n-2->H e (false,D) ah (false,PumpSpec.afterFires ⟨p,.alt1,hd⟩ k f)->k % 2=(A.card+B.card) % 2->tr.length<=3*n:=λhd ah k aj Y cM=>by{let ps:VJ n e _:=⟨p,.alt1,hd⟩;let g:=ps.afterFires k f;(have b9:g p=(t.1 !=t.2 p):=by{dsimp only[g,f];rw[CD ps rfl,Ah aE,bU,cM];by_cases hm:(A.card+B.card) % 2=1<;>simp[hm]});have bF:∀j≠p,g j=t.2 j:=λj U=>by{dsimp only[g,f];rw[ps.afterFires_ne _ _ U];by_cases S:j∈O;exact Bn S;rw[Ah S];rw[ai,Ul,Um]at S;cases aD:t.2 j;rfl;exact Vx ⟨⟨U,Uo j⟩,by simp[aD]⟩ S};rw[<-bo]at Y;change H e s0 ah (false,g)at Y;cases b0:t.1;{have bX:g=t.2:=funext λj=>by{by_cases h:j=p;subst h;simpa[b0]using b9;exact bF j h};rw[bX,show(false,t.2)=t from Vm b0.symm rfl]at Y;have:=o.2 ah (AT bH Y);omega};{have bK:H e (false,g) [⟨p,false,!t.2 p,true,t.2 p⟩] t := ⟨rfl,by simpa[b0]using b9,by cases t.2 p;exact ae.2;exact ae.1,by ext j;exact b0.symm;by_cases h:j=p;subst h;simp[Ag];simp[Ag,update_of_ne h,bF j h]⟩;have:=o.2 _ (AT bH (Aj Y bK));simp at this;omega}});obtain bj|bp:=bJ;{obtain⟨ah,aj,Y⟩:=DL ⟨p,.alt1,ae⟩ S0 S1 A B false false t.2 (D) X av ax aw as au aE (by omega) (by simp[PumpSpec.ready,PumpKind.activeBit]) ag ad br bs;have:=UG (UL:B⊆S0∪S1∪A∪B);exact b2 ae ah _ (by simp only[PumpKind.cost,toNat_false]at aj;omega) Y (by simp only[toNat_false];omega)};{obtain⟨ah,aj,Y⟩:=B1 ⟨p,.alt1,ap⟩ S0 S1 A B false false t.2 (D) X av ax aw as au aE (by omega) (by simp[PumpSpec.ready,PumpKind.activeBit]) ag ad br bs;have:=UG (UL.trans UK:A⊆S0∪S1∪A∪B);exact b2 ap ah _ (by simp only[PumpKind.cost,toNat_false]at aj;omega) Y (by simp only[toNat_false];omega)}}});{push Not at bJ;let PA:=A0.filter (λj=>e j Aa Ab);let OA:=A0.filter (λj=>¬e j Aa Ab);let PB:=B0.filter (λj=>e j Ac Ui);let OB:=B0.filter (λj=>¬e j Ac Ui);have az:PA∪OA=A0:=(KH A0 _).1;have cJ:Disjoint PA OA:=(KH A0 _).2;have aG:PB∪OB=B0:=(KH B0 _).1;have cH:Disjoint PB OB:=(KH B0 _).2;have cK:p∉V:=by{simp[V,A0,B0,af]};let l:=Dy A0 B0;(have bv:∀{tr':VI n}{st:Uh n}{ab:ℤ×ℤ},H e st tr' t->ab.1<=(A4 OA st.2:ℤ)->ab.2<=(A4 OB st.2:ℤ)->∃w,AY (e p) (st.1,st.2 p,l st.2) w (t.1,t.2 p,l t.2)/\(Br PA.card PB.card (l st.2) ab w).1<=(A4 OA t.2:ℤ)/\(Br PA.card PB.card (l st.2) ab w).2<=(A4 OB t.2:ℤ)/\((∃m∈tr',m.s1=true)->DF (st.1,st.2 p,l st.2) w):=by{intro tr';induction tr' with| nil=>{intro _ _ c6 ha hb;subst c6;exact⟨[],rfl,ha,hb,λ⟨_,hm,_⟩=>by simp at hm⟩} | cons m ms ih=>{intro st ab ⟨aA,aj,aQ,a7⟩ ha hb;let st':=Ag st m;change H e st' ms t at a7;(have bI:∀(d:L)(aq:Ub n),(∀j∈aq,j∈af/\e j (d,false) (!d,true)/\¬e j (!d,true) (d,false))->(A4 aq st.2:ℤ)<=A4 aq st'.2:=λd aq hS=>by{by_cases h:m.tid∈aq;({obtain⟨hW,h0,dj⟩:=hS m.tid h;(obtain⟨x,R⟩|⟨x,R⟩:=(aa d m.tid hW h0).1 _ _ aQ<;>simp only[Vn]at x R);{have hu:=II h (aj.trans x.2);dsimp only[st',Ag];rw[R.2];simp at hu;omega};{exact Vx (by rwa[x.1,x.2,R.1,R.2]at aQ) dj}});{dsimp only[st',Ag];rw[Cy h]}});have aO:=bI false OA λj S=>let⟨x,R⟩:=Ul.mp S;let⟨hW,h0⟩:=Ul.mp x;⟨hW,h0,R⟩;have aS:=bI true OB λj S=>let⟨x,R⟩:=Ul.mp S;let⟨hW,h0⟩:=Ul.mp x;⟨hW,h0,R⟩;by_cases ar:m.tid=p;{have hq:l st'.2=l st.2:=by{simp only[l,Dy,st',Ag,ar,Cy (λh=>cK (UH _ h)),Cy (λh=>cK (UI _ h))]};obtain⟨w,hw,aH,aF,aM⟩:=ih a7 (ha.trans aO) (hb.trans aS);have cm:st.2 p=m.l1:=ar▸aj;have b3:Bp (st.1,st.2 p,l st.2) (.p m.s2 m.l2)=(st'.1,st'.2 p,l st'.2):=by{rw[hq];simp[Bp,st',Ag,ar]};refine⟨.p m.s2 m.l2::w,⟨by rw[aA,cm];exact ar▸aQ,by rwa[b3]⟩,by simpa[Br,Bh,<-hq]using aH,by simpa[Br,Bh,<-hq]using aF,λ⟨m',hm',aZ⟩=>?_⟩;obtain rfl|cs:=U7.mp hm';exact⟨_,Di _ _,aA.trans aZ⟩;obtain⟨z,hz,dk⟩:=aM ⟨m',cs,aZ⟩;exact⟨z,U5 _ (by rwa[b3]),dk⟩};{have bd:st'.2 p=st.2 p:=by{simp[st',Ag,update_of_ne (Vo ar)]};have be:m.tid∈af:=Um.mpr ⟨ar,Uo _⟩;(have cu:∀d,e m.tid (d,false) (!d,true)->m.s1=!m.s2/\l st'.2=l st.2+if m.s2 then 1 else -1:=λd h0=>by{(have hd:m.tid∈(if d then B0 else A0):=by{cases d<;>exact Ul.mpr ⟨be,h0⟩});obtain⟨x,R⟩|⟨x,R⟩:=(aa d m.tid be h0).1 _ _ aQ<;>simp only[Vn]at x R <;> (cases d<;>simp only[↓reduceIte,UV]at hd x R; all_goals (have hu:=II hd (aj.trans x.2);exact⟨by simp[x.1,R.1],by dsimp only[l,Dy,st',Ag];rw[R.1,R.2];(first|rw[Cy (UB.mp r hd)]|rw[Cy (UA.mp r hd)]);simp at hu ⊢;omega⟩))});obtain al|⟨h0,_⟩|⟨h0,_⟩:=bk m.tid be;{have cS:=ac al;have hq:l st'.2=l st.2:=by{simp only[l,Dy,st',Ag,Cy (λh=>cS (UH _ h)),Cy (λh=>cS (UI _ h))]};have ci:st'.1=st.1:=(al _ _ aQ).symm.trans aA.symm;obtain⟨w,hw,aH,aF,aM⟩:=ih a7 (ha.trans aO) (hb.trans aS);rw[ci,bd,hq]at hw aM;rw[hq]at aH aF;exact⟨w,hw,aH,aF,λ⟨m',hm',aZ⟩=>(U7.mp hm').elim (λh=>⟨_,Di _ _,by subst h;exact aA.trans aZ⟩) (λh=>aM ⟨m',h,aZ⟩)⟩};all_goals {have bf:=by{first|exact cu false h0|exact cu true h0};have cW:(A4 PA st'.2:ℤ)<=PA.card:=by{exact_mod_cast UF PA _};have cU:(A4 PB st'.2:ℤ)<=PB.card:=by{exact_mod_cast UF PB _};have dz:l st'.2=(A4 PA st'.2+A4 OA st'.2:ℤ)-(A4 PB st'.2+A4 OB st'.2:ℤ):=by{dsimp only[l,Dy];rw[<-az,<-aG,Id cJ,Id cH];omega};(cases ck:m.s2<;>simp only[ck,↓reduceIte,UV,UX,UW]at bf);{obtain⟨w,hw,aH,aF,_⟩:=ih a7 (ab:=(ab.1,max ab.2 (ab.1-(l st.2-1)-PB.card))) (ha.trans aO) (by omega);exact⟨.d::w,⟨by simp[Ku,aA,bf.1],by rwa[show Bp (st.1,st.2 p,l st.2) .d=(st'.1,st'.2 p,l st'.2) from Vm ck.symm (Vm bd.symm (by dsimp only[Bp];omega))]⟩,by simpa[Br,Bh,Dw,show l st.2-1=l st'.2 by omega]using aH,by simpa[Br,Bh,Dw,show l st.2-1=l st'.2 by omega]using aF,λ_=>⟨_,Di _ _,by simp[aA,bf.1]⟩⟩};{obtain⟨w,hw,aH,aF,_⟩:=ih a7 (ab:=(max ab.1 (ab.2+(l st.2+1)-PA.card),ab.2)) (by omega) (hb.trans aS);exact⟨.u::w,⟨by simp[Ku,aA,bf.1],by rwa[show Bp (st.1,st.2 p,l st.2) .u=(st'.1,st'.2 p,l st'.2) from Vm ck.symm (Vm bd.symm (by dsimp only[Bp];omega))]⟩,by simpa[Br,Bh,Dw,show l st.2+1=l st'.2 by omega]using aH,by simpa[Br,Bh,Dw,show l st.2+1=l st'.2 by omega]using aF,λ_=>⟨_,U5 _ (Di _ _),rfl⟩⟩}}}}});have cz:l s0.2=0:=by{simp[l,Dy,A4,G]};obtain⟨w0,cG,b6,b4,bO⟩:=bv (st:=s0) (ab:=(0,0)) a8 (by simp[A4,G]) (by simp[A4,G]);rw[cz,a3,G]at cG bO;rw[cz]at b6 b4;have c4:l t.2=(A.card:ℤ)-(B.card:ℤ):=rfl;obtain⟨w,dv,hw,aH,aF,aM⟩:=MJ ds dd cx (bG p) (aC:=OA.card) (bC:=OB.card) (need1:=decide S1.Nonempty) (by omega) cG ⟨b6.trans (by exact_mod_cast UF OA _),b4.trans (by exact_mod_cast UF OB _)⟩ (λh=>by obtain⟨j,S⟩:=Vq h;obtain⟨m,hm,_,di,_⟩:=(Ul.mp S).2.2.2.2;exact bO ⟨m,hm,Vw Prod.fst di⟩);have bB:∀j∈OA,e j Ab Aa/\t.2 j=true:=λj S=>let⟨cX,R⟩:=Ul.mp S;let⟨hW,x⟩:=Ul.mp cX;⟨x,(aa false j hW x).2 R⟩;have bD:∀j∈OB,e j Ui Ac/\t.2 j=true:=λj S=>let⟨c8,R⟩:=Ul.mp S;let⟨hW,x⟩:=Ul.mp c8;⟨x,(aa true j hW x).2 R⟩;have cE:p∉S0:=by{simp[S0,af]};have b7:p∉S1:=by{simp[S1,af]};obtain⟨cY,db,cy⟩:=BG false S0 (λ_=>true) (D) (λ_ S=>(Ul.mp S).2.2.2);let l0:=Ad S0 (λ_=>true) (D);have bz:l0 p=false:=Ah cE;have bE:∀j≠p,j∉V->j∉S1->l0 j=t.2 j:=λj U am aK=>by{dsimp only[l0];by_cases bh:j∈S0;exact(Bn bh).trans (Ul.mp bh).2.2.1.symm;rw[Ah bh];cases aD:t.2 j;rfl;have b8:j∈O:=by{rw[ai];simp[af,U,aD]};simp only[O,mem_union]at b8;obtain((h|h)|h)|h:=b8;exact Vx h bh;exact Vx h aK;exact Vx (bc h) am;exact Vx (bb h) am};have aR:=@ML n e p PA OA PB OB (by rwa[az,aG]) cJ cH (by rwa[az,aG]) (λ_ S=>⟨(Ul.mp (Ul.mp S).1).2,(Ul.mp S).2⟩) (λj S=>(bB j S).1) (λ_ S=>⟨(Ul.mp (Ul.mp S).1).2,(Ul.mp S).2⟩) (λj S=>(bD j S).1);simp only[FH,az,aG]at aR;let bN (f:Ua n) (q a b:ℤ):=(A4 OA f:ℤ)=a/\(A4 OB f:ℤ)=b/\l f=q/\(A4 PA f=0\/A4 PB f=0);have aX:∀{bS:Ub n}{f:Ua n}{q a b},Disjoint bS V->bN f q a b->bN (Ad bS (λ_=>true) f) q a b:=λ{bS f _ _ _} df h=>by{have bt:∀aq⊆V,A4 aq (Ad bS (λ_=>true) f)=A4 aq f:=λaq dc => Vw card (filter_congr λj S=>by simp[Ah (UA.mp df (dc S))]);dsimp only[bN,l,Dy]at h ⊢;rwa[bt PA ((UN _ _).trans UK),bt OA ((UN _ _).trans UK),bt PB ((UN _ _).trans UL),bt OB ((UN _ _).trans UL),bt A0 UK,bt B0 UL]};have bM:bN l0 0 0 0:=aX aP (by simp[bN,l,Dy,A4]);have cw:∃ah lf,ah.length=w.length+S1.card/\H e (false,l0) ah (t.1,lf)/\lf p=t.2 p/\l lf=l t.2/\(∀j≠p,j∉V->lf j=t.2 j):=by{by_cases aN:S1.Nonempty;{obtain⟨w1,w2,u,bx,c7,c5,cO,_⟩:=Ho (λz:Cx=>z.1=true) hw (aM (Vr aN));have cd:=Kx PA.card PB.card u.2.2 (Br PA.card PB.card 0 (0,0) w1) w2;have ay:(Br PA.card PB.card u.2.2 (Br PA.card PB.card 0 (0,0) w1) w2).1<=OA.card/\(Br PA.card PB.card u.2.2 (Br PA.card PB.card 0 (0,0) w1) w2).2<=OB.card:=by{have:=And.intro aH aF;dsimp only[Br]at this ⊢;rw[bx,B6 c7,JA]at this;exact this};obtain⟨cC,lm,cR,cl,cD,bl,dm⟩:=aR (st:=(false,l0)) (by dsimp only;rwa[bz]) (cd.1.trans ay.1) (cd.2.trans ay.2) bM;obtain⟨cT,cA,ce⟩:=BG true S1 (λ_=>true) lm (λj S=>by rw[bl j (λh=>b7 (h▸S)) (UB.mp aB S)];dsimp only[l0];rw[Ah (UA.mp X S)];exact(Ul.mp S).2.2.2.2);let lm':=Ad S1 (λ_=>true) lm;obtain⟨cP,lf,cL,cf,a2,cB,cg⟩:=aR (st:=(true,lm')) (by dsimp only;rw[show lm' p=u.2.1 by simp[lm',Ah b7,cD],<-cO];exact c5) ay.1 ay.2 (aX aB dm);refine⟨cC++cT++cP,lf,by rw[bx];simp[cR,cA,cL];omega,Aj (Aj (by rwa[cO]at cl) ce) cf,a2,cg.2.2.1,λj U am=>?_⟩;rw[cB j U am];dsimp only[lm'];by_cases aK:j∈S1;exact(Bn aK).trans (Ul.mp aK).2.2.1.symm;rw[Ah aK,bl j U am];exact bE j U am aK};{rw[not_nonempty_iff_eq_empty]at aN;obtain⟨ah,lf,aj,Y,a2,bl,cg⟩:=aR (st:=(false,l0)) (by dsimp only;rwa[bz]) aH aF bM;exact⟨ah,lf,by simp[aj,aN],Y,a2,cg.2.2.1,λj U am=>by rw[bl j U am];exact bE j U am (by simp[aN])⟩}};obtain⟨ah,lf,aj,Y,a2,c9,bP⟩:=cw;let bL (aq:Ub n):=aq.filter (λj=>!lf j&&t.2 j);let a4 (aq:Ub n):=aq.filter (λj=>lf j&&!t.2 j);let NP:=bL A0∪a4 B0;let NM:=bL B0∪a4 A0;have bA:NP.card=NM.card:=by{have dD:=UE (r.mono (UN (λj=>!lf j&&t.2 j) A0) (UN (λj=>lf j&&!t.2 j) B0));have dA:=UE (r.symm.mono (UN (λj=>!lf j&&t.2 j) B0) (UN (λj=>lf j&&!t.2 j) A0));have x:=MK A0 lf t.2;have R:=MK B0 lf t.2;dsimp only[l,Dy,NP,NM,bL,a4]at c9 ⊢;omega};(have cn:Disjoint NP NM:=UB.mpr λj x R=>by{simp only[NP,NM,bL,a4,mem_union,mem_filter]at x R;(obtain⟨x,c1⟩|⟨x,c1⟩:=x<;>obtain⟨R,c2⟩|⟨R,c2⟩:=R);exact UB.mp r x R;({cases h:lf j<;>simp[h]at c1 c2});({cases h:lf j<;>simp[h]at c1 c2});exact UB.mp r R x});(have bg:∀(b:L) j,j∈(if b then NM else NP)->e j (b,lf j) (!b,t.2 j):=λb j S=>by{(cases b<;>simp only[↓reduceIte,UV]at S ⊢ <;> obtain h|h:=Un.mp S<;>(have⟨hm,hc⟩:=Ul.mp h;cases x:lf j<;>cases R:t.2 j<;>simp[x,R]at hc));exact(Ul.mp hm).2;{rw[<-aG]at hm;obtain hP|hO:=Un.mp hm;exact(Ul.mp hP).2;exact Vx ((bD j hO).2.symm.trans R) (by decide)};exact(Ul.mp hm).2;{rw[<-az]at hm;obtain hP|hO:=Un.mp hm;exact(Ul.mp hP).2;exact Vx ((bB j hO).2.symm.trans R) (by decide)}});(have bV:Ad (NP∪NM) t.2 lf=t.2:=funext λj=>by{by_cases S:j∈NP∪NM;exact Bn S;rw[Ah S];by_cases U:j=p;exact U▸a2;by_cases am:j∈V;swap;exact bP j U am;by_contra bF;apply S;simp only[V,NP,NM,bL,a4,mem_union,mem_filter]at am ⊢;cases x:lf j<;>cases R:t.2 j<;>simp[x,R]at bF ⊢<;>obtain h|h:=am<;>simp[h]});have aT:NP∪NM⊆V:=union_subset (union_subset ((UN _ _).trans UK) ((UN _ _).trans UL)) (union_subset ((UN _ _).trans UL) ((UN _ _).trans UK));have cj:S0.card+S1.card+(NP.card+NM.card)<=n-1:=by{have x:=UG (union_subset (union_subset (UN _ _) (UN _ _)) (aT.trans (union_subset (UN _ _) (UN _ _))):S0∪S1∪(NP∪NM)⊆af);rw[UE (Uz.mpr ⟨aP.mono_right aT,aB.mono_right aT⟩),UE X,UE cn,Uq (Uo p),Us,Vl]at x;omega};obtain⟨bW,cZ,bK⟩:=(by cases t.1;exact FT NP NM cn bA t.2 lf (bg false) (bg true);exact J0 NP NM cn bA t.2 lf (bg false) (bg true):∃bW,bW.length=NP.card+NM.card/\H e (t.1,lf) bW (t.1,Ad (NP∪NM) t.2 lf));have:=o.2 (cY++ah++bW) (by rw[bo];exact AT bH (Aj (Aj cy Y) (by rwa[bV]at bK)));simp only[U9,db,aj,cZ]at this;omega}}
lemma Cn{n:ℕ}{f:Z n}{S:Ub n}{tgt:Ua n}{g s2:L}{c l2:Ua n}{h:VI n}(e:H f (g,c) h (s2,l2))(b:∀m∈h,m.tid∉S):H f (g,Ad S tgt c) h (s2,Ad S tgt l2):=by{induction h generalizing g c with| nil=>{obtain⟨rfl,rfl⟩:=Vz e;rfl} | cons m _ o=>{obtain⟨r,t,l,a⟩:=e;have k:m.tid∉S:=b m (by simp);refine⟨r,by dsimp only;rwa[Ah k],l,?_⟩;(rw[show Ag (g,Ad S tgt c) m=(m.s2,Ad S tgt (update c m.tid m.l2)) from by{ext j;rfl;dsimp only[Ag];by_cases i:j=m.tid;subst i;simp[Ah k];by_cases q:j∈S<;>simp[update_of_ne i,q,Bn,Ah]}]);exact o a λx s=>b x (by simp[s])}}
lemma FV{n:ℕ}{b:Z n}{p:Fin n}{d a:L}(f:Ak (b p) d a):∃ps:VJ n b d,ps.tid=p/\ps.kind.activeBit=T a/\ps.kind.isAlt=K/\ps.kind.cost<=2/\(Ai (b p) d a->ps.kind.cost=1):=by{by_cases c:Ai (b p) d a;{exact⟨⟨p,.pres1 a,c⟩,rfl,rfl,rfl,by simp[PumpKind.cost],λ_=>rfl⟩};{obtain h1'|e|e:=f;exact Vx h1' c;{exact⟨⟨p,.pres2A a,e⟩,rfl,rfl,rfl,by simp[PumpKind.cost],λh=>Vx h c⟩};{exact⟨⟨p,.pres2B a,e⟩,rfl,rfl,rfl,by simp[PumpKind.cost],λh=>Vx h c⟩}}}
end c1_Lift
structure Part5 {n : ℕ} (P : Z n) (W : Ue (Fin n)) (b t : Fin n → L) where
 S0:Ue (Fin n)
 S1:Ue (Fin n)
 A0:Ue (Fin n)
 B0:Ue (Fin n)
 AB:Ue (Fin n)
 d01:Disjoint S0 S1
 d0A:Disjoint S0 A0
 d0B:Disjoint S0 B0
 d0AB:Disjoint S0 AB
 d1A:Disjoint S1 A0
 d1B:Disjoint S1 B0
 d1AB:Disjoint S1 AB
 dAB0:Disjoint A0 B0
 dAAB:Disjoint A0 AB
 dBAB:Disjoint B0 AB
 hOeq:S0∪S1∪A0∪B0∪AB=W.filter (λi=>decide (b i≠t i))
 mem_S0:∀i,i∈S0↔i∈W/\b i≠t i/\P i (false,b i) (false,t i)
 mem_S1:∀i,i∈S1↔i∈W/\b i≠t i/\¬P i (false,b i) (false,t i)/\P i (true,b i) (true,t i)
 mem_A0:∀i,i∈A0↔i∈W/\b i≠t i/\¬P i (false,b i) (false,t i) /\
  ¬P i (true,b i) (true,t i)/\P i (false,b i) (true,t i)/\¬P i (true,b i) (false,t i)
 mem_B0:∀i,i∈B0↔i∈W/\b i≠t i/\¬P i (false,b i) (false,t i) /\
  ¬P i (true,b i) (true,t i)/\¬P i (false,b i) (true,t i)/\P i (true,b i) (false,t i)
 mem_AB:∀i,i∈AB↔i∈W/\b i≠t i/\¬P i (false,b i) (false,t i) /\
  ¬P i (true,b i) (true,t i)/\P i (false,b i) (true,t i)/\P i (true,b i) (false,t i)
abbrev VK{n:ℕ}:=@Part5 n
lemma Part5.eS0{n:ℕ}{P:Z n}{a:Ub n}{b t:Ua n}(c:VK P a b t):∀i∈c.S0,P i (K,b i) (K,t i):=λi e=>((c.mem_S0 i).mp e).2.2
lemma Part5.eS1{n:ℕ}{P:Z n}{a:Ub n}{b t:Ua n}(c:VK P a b t):∀i∈c.S1,P i (Q,b i) (Q,t i):=λi e=>((c.mem_S1 i).mp e).2.2.2
lemma Part5.eA0{n:ℕ}{P:Z n}{a:Ub n}{b t:Ua n}(c:VK P a b t):∀i∈c.A0,P i (K,b i) (Q,t i):=λi e=>((c.mem_A0 i).mp e).2.2.2.2.1
lemma Part5.eB0{n:ℕ}{P:Z n}{a:Ub n}{b t:Ua n}(c:VK P a b t):∀i∈c.B0,P i (Q,b i) (K,t i):=λi e=>((c.mem_B0 i).mp e).2.2.2.2.2
lemma Part5.eAB{n:ℕ}{P:Z n}{a:Ub n}{b t:Ua n}(c:VK P a b t):∀i∈c.AB,P i (K,b i) (Q,t i)/\P i (Q,b i) (K,t i):=λi e=>((c.mem_AB i).mp e).2.2.2.2
lemma Part5.eAm{n:ℕ}{P:Z n}{c:Ub n}{b t:Ua n}(a:VK P c b t):∀i∈a.A0∪a.AB,P i (K,b i) (Q,t i):=λi e=>(Un.mp e).elim (a.eA0 i) (λh=>(a.eAB i h).1)
lemma Part5.eBm{n:ℕ}{P:Z n}{c:Ub n}{b t:Ua n}(a:VK P c b t):∀i∈a.B0∪a.AB,P i (Q,b i) (K,t i):=λi e=>(Un.mp e).elim (a.eB0 i) (λh=>(a.eAB i h).2)
lemma Part5.eA0'{n:ℕ}{P:Z n}{a:Ub n}{b t:Ua n}(c:VK P a b t) :
 ∀i∈c.A0,P i (K,b i) (Q,t i)/\¬P i (K,b i) (K,t i)/\¬P i (Q,b i) (Q,t i)/\¬P i (Q,b i) (K,t i) :=
 λi j=>by obtain⟨_,_,e,f,h,g⟩:=(c.mem_A0 i).mp j;exact⟨h,e,f,g⟩
lemma Part5.eB0'{n:ℕ}{P:Z n}{a:Ub n}{b t:Ua n}(c:VK P a b t) :
 ∀i∈c.B0,P i (Q,b i) (K,t i)/\¬P i (K,b i) (K,t i)/\¬P i (Q,b i) (Q,t i)/\¬P i (K,b i) (Q,t i) :=
 λi j=>by obtain⟨_,_,e,f,h,g⟩:=(c.mem_B0 i).mp j;exact⟨g,e,f,h⟩
lemma Part5.hOeq_Am{n:ℕ}{P:Z n}{c:Ub n}{b t:Ua n}(a:VK P c b t) :
 a.S0∪a.S1∪(a.A0∪a.AB)∪a.B0=c.filter (λi=>decide (b i≠t i)):=by rw[<-a.hOeq];ext j;simp only[mem_union];tauto
lemma Part5.hOeq_Bm{n:ℕ}{P:Z n}{c:Ub n}{b t:Ua n}(a:VK P c b t) :
 a.S0∪a.S1∪a.A0∪(a.B0∪a.AB)=c.filter (λi=>decide (b i≠t i)):=by rw[<-a.hOeq];ext j;simp only[mem_union];tauto
lemma F8{n:ℕ}{P:Z n}(c:Ub n)(b t:Ua n)(a:∀i∈c,b i≠t i->∃j k,P i (j,b i) (k,t i)):Nonempty (VK P c b t):=by{classical let O:=c.filter (λi=>decide (b i≠t i));let f:=O.filter (λi=>P i (K,b i) (K,t i));let S1:=O.filter (λi=>¬P i (K,b i) (K,t i)/\P i (Q,b i) (Q,t i));let g:=O.filter (λi=>¬P i (K,b i) (K,t i)/\¬P i (Q,b i) (Q,t i)/\P i (K,b i) (Q,t i)/\¬P i (Q,b i) (K,t i));let e:=O.filter (λi=>¬P i (K,b i) (K,t i)/\¬P i (Q,b i) (Q,t i)/\¬P i (K,b i) (Q,t i)/\P i (Q,b i) (K,t i));let AB:=O.filter (λi=>¬P i (K,b i) (K,t i)/\¬P i (Q,b i) (Q,t i)/\P i (K,b i) (Q,t i)/\P i (Q,b i) (K,t i));refine⟨⟨f,S1,g,e,AB,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,λi=>by simp only[f,O,Finset.mem_filter,VG,and_assoc],λi=>by simp only[S1,O,Finset.mem_filter,VG,and_assoc],λi=>by simp only[g,O,Finset.mem_filter,VG,and_assoc],λi=>by simp only[e,O,Finset.mem_filter,VG,and_assoc],λi=>by simp only[AB,O,Finset.mem_filter,VG,and_assoc]⟩⟩;(all_goals try (exact UB.mpr λi o v=>by simp only[f,S1,g,e,AB,Finset.mem_filter]at o v;tauto));ext i;simp only[mem_union,f,S1,g,e,AB,O,Finset.mem_filter,VG];refine⟨λh=>by tauto,λ⟨l,q⟩=>?_⟩;by_cases r:P i (K,b i) (K,t i);tauto;by_cases o:P i (Q,b i) (Q,t i);tauto;by_cases s:P i (K,b i) (Q,t i);({by_cases w:P i (Q,b i) (K,t i)<;>tauto});{obtain⟨j,k,m⟩:=a i l q;cases j<;>cases k<;>first|exact Vx m r|exact Vx m s|exact Vx m o|tauto}}
lemma F9{n:ℕ}(hn:5<=n){P:Z n}{s0 t:Uh n}{X:VI n}(f:An P s0 t X)(ag:s0.1=false)(aj:s0.2=D)(ac:t.1=true){p:Fin n}{a1:L}(hp:Ak (J X p) true a1)(a:VK (J X) (univ.erase p) (D) t.2)(R:a.A0.card=(a.B0∪a.AB).card+1)(af:t.2 p=false\/J X p Ab Ac\/J X p Ui Aa\/J X p Ab Aa):X.length<=3*n:=by{classical let S:=J X;set B:=a.B0∪a.AB;set O:=a.S0∪a.S1∪a.A0∪B;have v:=Be f.1;have l:s0=(false,D):=Vm ag aj;have w:O=(univ.erase p).filter (λi=>decide (false≠t.2 i)):=a.hOeq_Bm;have b:p∉O:=by{rw[w];simp};have d0B:Disjoint a.S0 B:=Uy.mpr ⟨a.d0B,a.d0AB⟩;have d1B:Disjoint a.S1 B:=Uy.mpr ⟨a.d1B,a.d1AB⟩;have ab:Disjoint a.A0 B:=Uy.mpr ⟨a.dAB0,a.dAAB⟩;have e:∀j,j≠p->j∉O->t.2 j=false:=λj m g=>by{rw[w]at g;cases h:t.2 j;rfl;exact Vx (Ul.mpr ⟨Um.mpr ⟨m,Uo j⟩,by simp[h]⟩) g};have c (S0' S1':Ub n) (d01:Disjoint S0' S1') (d0A:Disjoint S0' a.A0) (d0B':Disjoint S0' B) (d1A:Disjoint S1' a.A0) (d1B':Disjoint S1' B) (hcov:∀j∉S0'∪S1'∪a.A0∪B,t.2 j=false) (e0:∀i∈S0',S i Ab (false,t.2 i)) (e1:∀i∈S1',S i Ui (true,t.2 i)):X.length<=3*n:=by{obtain⟨al,U,k⟩:=Fi (λ_=>Uj) S0' S1' a.A0 B (λ_=>0) false true t.2 (D) d01 d0A d0B' d1A d1B' ab e0 e1 a.eA0 a.eBm (by simp) (by simp) (by simp) (λ_ _=>rfl) (by simp[R]) (by simp[R]);have x:(true,Ad (S0'∪S1'∪a.A0∪B) t.2 (D))=t := Vm ac.symm (funext λj=>by dsimp only;by_cases g:j∈S0'∪S1'∪a.A0∪B;exact Bn g;rw[Ah g];exact(hcov j g).symm);simp only[Cj]at k;rw[x]at k;have V:=f.2 al (by rw[l];exact AT v k);have ao:=Finset.card_le_univ (S0'∪S1'∪a.A0∪B);rw[Vl]at ao;simp only[DV]at U;omega};by_cases ad:t.2 p=false;{exact c a.S0 a.S1 a.d01 a.d0A d0B a.d1A d1B (λj g=>by by_cases m:j=p;exact m▸ad;exact e j m g) a.eS0 a.eS1};(have s:t.2 p=true:=by{cases h:t.2 p<;>simp[h]at ad ⊢});obtain ae|aq|as|ah:=af;exact Vx ae ad;{exact c (insert p a.S0) a.S1 (Ux.mpr ⟨λh=>b (by simp[O,h]),a.d01⟩) (Ux.mpr ⟨λh=>b (by simp[O,h]),a.d0A⟩) (Ux.mpr ⟨λh=>b (by simp[O,h]),d0B⟩) a.d1A d1B (λj g=>e j (λh=>g (by simp[h])) (λh=>g (by simp only[O,mem_union,mem_insert]at h ⊢;tauto))) (λi o=>(mem_insert.mp o).elim (λh=>by subst h;rwa[s]) (a.eS0 i)) a.eS1};{exact c a.S0 (insert p a.S1) (Finset.disjoint_insert_right.mpr ⟨λh=>b (by simp[O,h]),a.d01⟩) a.d0A d0B (Ux.mpr ⟨λh=>b (by simp[O,h]),a.d1A⟩) (Ux.mpr ⟨λh=>b (by simp[O,h]),d1B⟩) (λj g=>e j (λh=>g (by simp[h])) (λh=>g (by simp only[O,mem_union,mem_insert]at h ⊢;tauto))) a.eS0 (λi o=>(mem_insert.mp o).elim (λh=>by subst h;rwa[s]) (a.eS1 i))};{obtain⟨ps,z,aa,y,au,_⟩:=FV hp;have q:O.card<=n-1:=by{rw[w];exact(UF _ _).trans (by rw[Uq (Uo p),Us,Vl])};cases ak:a1;{obtain⟨al,U,k⟩:=B1 ps a.S0 a.S1 a.A0 B false false t.2 (D) a.d01 a.d0A d0B a.d1A d1B ab (z▸b) (by omega) (by simp[PumpSpec.ready,aa,ak]) a.eS0 a.eS1 a.eA0 a.eBm;rw[ps.afterFires_of_not_alt y]at k;rw[show a.A0.card-B.card+false.toNat-false.toNat=1 by simp[R],Nat.mul_one]at U;have A:=E1 b t.2 (D) (by rwa[s]);rw[show(true,Ad (insert p O) t.2 (D))=t from Vm ac.symm (funext λj=>by dsimp only;by_cases g:j∈insert p O;exact Bn g;rw[Ah g];simp only[mem_insert,not_or]at g;exact(e j g.1 g.2).symm)]at A;have V:=f.2 _ (by rw[l];exact AT v (Aj k A));dsimp only[O]at q;simp only[U9,Vc,Vd,U]at V;omega};{let Y:=update (D) p true;have G:∀i∈O,Y i=false:=λi o=>Uv (λh=>b (by rwa[<-h])) _ _;obtain⟨ap,ai,r⟩:=B1 ps a.S0 a.S1 a.A0 B true true t.2 Y a.d01 a.d0A d0B a.d1A d1B ab (z▸b) (by omega) (by simp[PumpSpec.ready,aa,z,ak,Y]) (λi o=>by rw[G i (by simp[O,o])];exact a.eS0 i o) (λi o=>by rw[G i (by simp[O,o])];exact a.eS1 i o) (λi o=>by rw[G i (by simp[O,o])];exact a.eA0 i o) (λi o=>by rw[G i (by simp[O,o])];exact a.eBm i o);rw[show a.A0.card-B.card+true.toNat-true.toNat=1 by simp[R],Nat.mul_one]at ai;have x:(true,Ad O t.2 Y)=t:=Vm ac.symm (funext λj=>by dsimp only;by_cases g:j∈O;exact Bn g;rw[Ah g];by_cases m:j=p;subst m;simp[Y,s];simp[Y,Function.update_of_ne m,e j m g]);rw[ps.afterFires_of_not_alt y]at r;change H S (true,Y) ap (true,Ad O t.2 Y)at r;rw[x]at r;have A:H S (false,D) [⟨p,false,false,true,true⟩] (true,Y):=⟨rfl,rfl,ah,rfl⟩;have V:=f.2 _ (by rw[l];exact AT v (Aj A r));dsimp only[O]at q;simp only[U9,Vc,Vd,ai]at V;omega}}}
lemma HF{n:ℕ}(q:5<=n){P:Z n}{o t:Uh n}{k:VI n}(c:An P o t k)(f:o.1=K)(h:o.2=D){p:Fin n}{a:L}(l:∀j,¬Af (J k j) K)(b:VK (J k) (univ.erase p) (D) t.2)(r:(Ai (J k p) K a/\(b.A0∪b.AB).card+2<=b.B0.card)\/((AU (J k p) K a\/A3 (J k p) K a)/\(b.A0∪b.AB).card+1<=b.B0.card)):k.length<=3*n:=by{have g:=Uy.mpr ⟨b.d0A,b.d0AB⟩;have i:=Uy.mpr ⟨b.d1A,b.d1AB⟩;have e:=Uz.mpr ⟨b.dAB0,b.dBAB.symm⟩;obtain⟨s,m⟩|⟨v,m⟩:=r;exact Eb q c h s b.d01 g b.d0B i b.d1B e b.hOeq_Am b.eS0 b.eS1 b.eAm b.eB0' (Ae ⟨m,f,λj _=>l j⟩);exact Ec q c h v (λj _=>l j) b.d01 g b.d0B i b.d1B e b.hOeq_Am b.eS0 b.eS1 b.eAm b.eB0' (Ae ⟨m,f,l p⟩)}
lemma ED{n:ℕ}(o:5<=n){P:Z n}{q t:Uh n}{l:VI n}(c:An P q t l)(k:q.1=K)(f:q.2=D){p:Fin n}{a:L}(i:∀j,¬Af (J l j) Q)(b:VK (J l) (univ.erase p) (D) t.2)(v:(Ai (J l p) Q a/\(b.B0∪b.AB).card+2<=b.A0.card)\/((AU (J l p) Q a\/A3 (J l p) Q a)/\((t.1=K/\(b.B0∪b.AB).card+1<=b.A0.card)\/(b.B0∪b.AB).card+2<=b.A0.card))):l.length<=3*n:=by{have h:=Uy.mpr ⟨b.d0B,b.d0AB⟩;have e:=Uy.mpr ⟨b.d1B,b.d1AB⟩;have g:=Uy.mpr ⟨b.dAB0,b.dAAB⟩;obtain⟨w,m⟩|⟨s,⟨r,m⟩|m⟩:=v;exact Dh o c k f w (λj _=>i j) (Ae (Ae (i p))) b.d01 b.d0A h b.d1A e g b.hOeq_Bm b.eS0 b.eS1 b.eA0' b.eBm m;exact EN o c k f r s i b.d01 b.d0A h b.d1A e g b.hOeq_Bm b.eS0 b.eS1 b.eA0' b.eBm m;exact CU o c f s (λj _=>i j) b.d01 b.d0A h b.d1A e g b.hOeq_Bm b.eS0 b.eS1 b.eA0' b.eBm m}
lemma IJ{n:ℕ}(hn:5<=n){P:Z n}{s0 t:Uh n}{v:VI n}(b:An P s0 t v)(l:s0.1=K)(g:s0.2=D){p:Fin n}{a:L}(aj:Ak (J v p) K a)(ag:Ak (J v p) Q a)(e:∀i d,¬Af (J v i) d){m:VJ n (J v) K}{o:VJ n (J v) Q}(ab:m.tid=p)(S:m.kind.activeBit=T a)(O:m.kind.isAlt=K)(R:Ai (J v p) K a->m.kind.cost=1)(U:o.tid=p)(Y:o.kind.activeBit=T a)(x:o.kind.isAlt=K)(y:Ai (J v p) Q a->o.kind.cost=1)(f:VK (J v) (univ.erase p) (D) t.2):let c:=J v;let pA:Prop:=t.2 p=Q/\¬c p Ab Ac/\¬c p Ui Aa/\c p Ab Aa;let pB:Prop:=t.2 p=Q/\¬c p Ab Ac/\¬c p Ui Aa/\c p Ui Ac;v.length<=3*n\/(f.B0.card<=(f.A0∪f.AB).card+(if m.kind.cost=1 then 1 else if pA then 1 else 0)/\f.A0.card<=(f.B0∪f.AB).card+(if o.kind.cost=1 then 1 else if t.1=Q/\pB then 2 else 0)):=by{classical intro c pA pB;have q:∀{d:L}{ps:VJ n c d},ps.tid=p->ps.kind.activeBit=T a->ps.kind.isAlt=K->ps.kind.cost=1->Ai (c p) d a:=λ{d} {ps} ht ha am hc=>by{cases hk:ps.kind with| pres1 a'=>{obtain rfl:a'=a:=by{simpa[hk,PumpKind.activeBit]using ha};simpa[hk,ht]using ps.valid} | alt1=>{simp[hk,PumpKind.isAlt]at am} | pres2A _=>{simp[hk,PumpKind.cost]at hc} | pres2B _=>{simp[hk,PumpKind.cost]at hc}};by_cases z:f.B0.card<=(f.A0∪f.AB).card+(if m.kind.cost=1 then 1 else if pA then 1 else 0);({by_cases k:f.A0.card<=(f.B0∪f.AB).card+(if o.kind.cost=1 then 1 else if t.1=Q/\pB then 2 else 0);exact Ae ⟨z,k⟩;{left;by_cases G:o.kind.cost=1;{exact ED hn b l g (λj=>e j Q) f (Uf ⟨q U Y x G,by simp only[G,↓reduceIte]at k;omega⟩)};{simp only[G,↓reduceIte]at k;have ad:AU (c p) Q a\/A3 (c p) Q a:=ag.elim (λh1=>Vx (y h1) G) id;cases r:t.1;{exact ED hn b l g (λj=>e j Q) f (Ae ⟨ad,Uf ⟨r,by simp only[r,UV,false_and,↓reduceIte]at k;omega⟩⟩)};{by_cases w:f.A0.card=(f.B0∪f.AB).card+1/\¬pB;({(have X:t.2 p=K\/c p Ab Ac\/c p Ui Aa\/c p Ab Aa:=by{by_contra hno;push Not at hno;(have V:t.2 p=Q:=by{cases h:t.2 p<;>simp[h]at hno ⊢});obtain⟨s1,s2,hs⟩:=AK (by simpa[g]using AM (Ap b.1) p) (by simp[V]);rw[V]at hs;cases s1<;>cases s2;exact hno.2.1 hs;exact hno.2.2.2 hs;exact w.2 ⟨V,hno.2.1,hno.2.2.1,hs⟩;exact hno.2.2.1 hs});exact F9 hn b l g r ag f w.1 X});{exact ED hn b l g (λj=>e j Q) f (Ae ⟨ad,Ae (by{by_cases s:pB;simp only[r,s,and_self,↓reduceIte]at k;omega;simp only[r,s,and_false,↓reduceIte]at k;by_contra hlt;exact w ⟨by omega,s⟩})⟩)}}}}});{exact Uf <| HF hn b l g (λj=>e j K) f <| by{by_cases A:m.kind.cost=1;{exact Uf ⟨q ab S O A,by simp only[A,↓reduceIte]at z;omega⟩};{exact Ae ⟨aj.elim (λh1=>Vx (R h1) A) id,by simp only[A,↓reduceIte]at z;split_ifs at z<;>omega⟩}}}}
lemma Hy{n:ℕ}(hn:5<=n){P:Z n}{s0 t:Uh n}{X:VI n}(r:An P s0 t X)(ai:s0.1=K)(ap:s0.2=D){p:Fin n}{a:L}{g:VJ n (J X) K}{l:VJ n (J X) Q}(G:g.tid=p)(ad:g.kind.activeBit=T a)(v:g.kind.isAlt=K)(az:g.kind.cost<=2)(R:l.tid=p)(ae:l.kind.activeBit=T a)(s:l.kind.isAlt=K)(aG:l.kind.cost<=2){e f:L}{lu lv:Ua n}{m o:VI n}(aj:H (J X) (K,D) m (e,lu))(ar:H (J X) (f,lv) o t)(O:lu p=a)(aq:lv p=a)(aE:m.length<=3)(aA:o.length<=3)(b:VK (J X) (univ.erase p) lu lv){af ac:ℤ}(am:(b.B0.card:ℤ)-((b.A0∪b.AB).card:ℤ)<=af)(an:(b.A0.card:ℤ)-((b.B0∪b.AB).card:ℤ)<=ac)(x:(g.kind.cost:ℤ)*(af+f.toNat-e.toNat)+m.length+o.length<=11)(z:(l.kind.cost:ℤ)*(ac+e.toNat-f.toNat)+m.length+o.length<=11):X.length<=3*n:=by{classical let aB:=J X;let U:=univ.erase p;have ay:U.card=n-1:=by{rw[Uq (Uo p),Us,Vl]};(have S (k:ℕ) (hk:k<=b.AB.card) (k0 k1:ℕ) (hbal:b.A0.card+k+k0+e.toNat=b.B0.card+(b.AB.card-k)+k1+f.toNat) (hconn:1<=(if e then b.B0.card+(b.AB.card-k)else b.A0.card+k)+if e then k1 else k0) (hlen:k0*g.kind.cost+k1*l.kind.cost+m.length+o.length<=11):X.length<=3*n:=by{obtain⟨ao,w,as⟩:=Finset.exists_subset_card_eq hk;let A:=b.A0∪ao;let B:=b.B0∪(b.AB \ ao);have aO:A.card=b.A0.card+k:=by{rw[UE (b.dAAB.mono_right w),as]};have aM:B.card=b.B0.card+(b.AB.card-k):=by{rw[UE (b.dBAB.mono_right UM),Finset.card_sdiff,Finset.inter_eq_left.mpr w,as]};have hO:b.S0∪b.S1∪A∪B=U.filter (λi=>decide (lu i≠lv i)):=by{rw[<-b.hOeq];ext j;simp only[A,B,mem_union,Finset.mem_sdiff];grind};let ps:∀d:L,Ug (VJ n aB d) | false=>T g | true=>T l;(obtain⟨aN,ak,Y⟩:=Fi ps b.S0 b.S1 A B (λd=>if d then k1 else k0) e f lv lu b.d01 (Uy.mpr ⟨b.d0A,b.d0AB.mono_right w⟩) (Uy.mpr ⟨b.d0B,b.d0AB.mono_right UM⟩) (Uy.mpr ⟨b.d1A,b.d1AB.mono_right w⟩) (Uy.mpr ⟨b.d1B,b.d1AB.mono_right UM⟩) (Uz.mpr ⟨Uy.mpr ⟨b.dAB0,b.dAAB.mono_right UM⟩,Uy.mpr ⟨b.dBAB.symm.mono_left w,Finset.disjoint_sdiff⟩⟩) b.eS0 b.eS1 (λi hi=>(Un.mp hi).elim (b.eA0 i) λh=>(b.eAB i (w h)).1) (λi hi=>(Un.mp hi).elim (b.eB0 i) λh=>(b.eAB i (UM h)).2) (λd q V=>by cases d;(simp only[ps,Option.mem_def,Vg]at V;subst V;rw[hO,G];simp[U]);(simp only[ps,Option.mem_def,Vg]at V;subst V;rw[hO,R];simp[U])) (λd q V=>by cases d;(simp only[ps,Option.mem_def,Vg]at V;subst V;simp[PumpSpec.ready,ad,G,O]);(simp only[ps,Option.mem_def,Vg]at V;subst V;simp[PumpSpec.ready,ae,R,O])) (λq0 h0 q1 h1 _=>by simp only[ps,Option.mem_def,Vg]at h0 h1;subst h0 h1;rw[v,s]) (λd h=>by cases d<;>simp[ps]at h) (by simp only[UV,↓reduceIte];omega) (λ_=>by cases e<;>simp only[UV,↓reduceIte]at hconn ⊢<;>omega));have aH:Ad (b.S0∪b.S1∪A∪B) lv lu=lv:=funext λj=>by{by_cases hj:j∈b.S0∪b.S1∪A∪B;exact Bn hj;rw[Ah hj];by_cases al:j=p;subst al;rw[O,aq];rw[hO]at hj;by_contra hne;exact hj (Ul.mpr ⟨Um.mpr ⟨al,Uo j⟩,Vr hne⟩)};simp only[ps,UV,↓reduceIte,Cj,DV,g.afterFires_of_not_alt v,l.afterFires_of_not_alt s,aH]at ak Y;have aL:(b.S0∪b.S1∪A∪B).card<=n-1:=hO▸(UF _ _).trans (by omega);have aF:=r.2 _ (by rw[show s0=(K,D) from Vm ai ap];exact AT (Be r.1) (Aj (Aj aj Y) ar));simp only[U9,ak]at aF;omega});(have aa (c d:ℕ) (b1 b2:L) (M:ℤ) (hd:1<=d) (hM:(d:ℤ)<=M) (hb:(c:ℤ)*(M+b1.toNat-b2.toNat)+m.length+o.length<=11):(d+b1.toNat-b2.toNat)*c+m.length+o.length<=11:=by{(have h1:((d+b1.toNat-b2.toNat:ℕ):ℤ)<=M+b1.toNat-b2.toNat:=by{cases b1<;>cases b2<;>simp only[toNat_false,toNat_true]at *<;>omega});have:=mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg c);rw[Nat.mul_comm];exact_mod_cast (show(c:ℤ)*((d+b1.toNat-b2.toNat:ℕ):ℤ)+m.length+o.length<=11 by omega)});(have aP:e.toNat<=1/\f.toNat<=1:=by{cases e<;>cases f<;>decide});have:=UE b.dAAB;have:=UE b.dBAB;by_cases aI:(b.A0∪b.AB).card+1<=b.B0.card;({exact S b.AB.card le_rfl (b.B0.card-(b.A0∪b.AB).card+f.toNat-e.toNat) 0 (by omega) (by cases e<;>simp only[toNat_false,↓reduceIte,UV]<;>omega) (by simpa using aa g.kind.cost (b.B0.card-(b.A0∪b.AB).card) f e af (by omega) (by omega) x)});by_cases aJ:(b.B0∪b.AB).card+1<=b.A0.card;({exact S 0 (Vk _) 0 (b.A0.card-(b.B0∪b.AB).card+e.toNat-f.toNat) (by omega) (by cases e<;>simp only[toNat_true,↓reduceIte,UV]<;>omega) (by simpa using aa l.kind.cost (b.A0.card-(b.B0∪b.AB).card) e f ac (by omega) (by omega) z)});by_cases aD:(b.A0.card+b.B0.card+b.AB.card) % 2=0;({exact S ((b.B0.card+b.AB.card-b.A0.card) / 2) (by omega) (if e=Q/\f=K then 0 else 1) (if e=K/\f=Q then 0 else 1) (by cases e<;>cases f<;>simp<;>omega) (by cases e<;>cases f<;>simp) (by cases e<;>cases f<;>simp<;>omega)});by_cases y:e=K/\f=Q;{exact S ((b.B0.card+b.AB.card-b.A0.card+1) / 2) (by omega) 0 0 (by simp[y.1,y.2];omega) (by simp[y.1];omega) (by omega)};{exact S ((b.B0.card+b.AB.card-b.A0.card-1) / 2) (by omega) (1+f.toNat-e.toNat) 0 (by cases e<;>cases f<;>simp at y ⊢<;>omega) (by cases e<;>cases f<;>simp at y ⊢<;>omega) (by cases e<;>cases f<;>simp at y ⊢<;>omega)}}
abbrev At:=L×L->L×L->L
def A9:ℕ->Uc
 | 0=>Ab
 | 1=>Ac
 | 2=>Ui
 | _=>Aa
def F(e:At)(u v:ℕ):L:=e (A9 u) (A9 v)
def Bb(e:At)(b a:L):At:=λu v=>e (xor b v.1,xor a v.2) (xor b u.1,xor a u.2)
noncomputable def I{n:ℕ}(a:Z n)(i:Fin n):At:=by{classical exact λu v=>decide (a i u v)}
lemma AA{n:ℕ}{a:Z n}{i:Fin n}{u v:Uc}:I a i u v=Q↔a i u v:=by{classical simp[I]}
lemma GE{n:ℕ}(a:Z n)(b:Uh n)(i:Fin n):I (Az b (Aq a)) i=Bb (I a i) b.1 (b.2 i):=by{classical funext u v;simp only[I,Bb,Az,Aq];by_cases h:a i (xor b.1 v.1,xor (b.2 i) v.2) (xor b.1 u.1,xor (b.2 i) u.2)<;>simp[h]}
def Al(e:At):L:=F e 0 2||F e 0 3||(F e 0 1&&(F e 1 2||F e 1 3))
structure S1Res where
 d:ℕ
 sh:L
 twQs:ℕ
 ol:L
 ok:L
abbrev VL:=S1Res
def B4:VL:=⟨0,K,0,K,K⟩
def B3(b:At)(a c e:ℕ):VL:=if F b 0 2 then⟨a+1,Q,0,K,Q⟩else if F b 0 3 then⟨a+1,Q,0,Q,Q⟩else if F b 0 1&&F b 1 2 then⟨a+2,Q,0,K,Q⟩else if F b 0 1&&F b 1 3 then⟨a+2,Q,0,Q,Q⟩else if e==1 then if c==2 then B4 else⟨a+1,Q,0,K,Q⟩else if e==2 then⟨a+1,Q,1,K,Q⟩else if e==3 then⟨a+2,Q,0,K,Q⟩else if e==4 then if c==2 then B4 else⟨a+2,Q,1,K,Q⟩else B4
def BI(c:At)(a:L)(b e:ℕ)(f:At):VL:=if !a then⟨0,K,0,K,Q⟩else if F c 0 1 then⟨1,K,0,K,Q⟩else if F c 0 3 then⟨1,Q,0,K,Q⟩else if !F c 2 1&&!F c 2 3 then B4 else let g:=!F c 2 1;if F c 0 2 then⟨2,g,0,K,Q⟩else let r:=B3 f 0 b e;if !r.ok then B4 else⟨r.d+1,g,r.twQs,r.ol,Q⟩
def BF(c:At)(a:L)(b e:ℕ)(f:At):VL:=if a&&F c 0 3 then⟨1,Q,0,K,Q⟩else if !a&&F c 0 2 then⟨1,Q,0,K,Q⟩else if !a&&F c 0 1&&F c 1 2 then⟨2,Q,0,K,Q⟩else if a&&F c 0 1&&F c 1 3 then⟨2,Q,0,K,Q⟩else if !a||F c 0 1 then B3 f (if !a then 0 else 1) b e else if !F c 2 3 then B4 else if F c 0 2 then⟨2,Q,0,K,Q⟩else let r:=B3 f 0 b e;if !r.ok then B4 else⟨r.d+1,Q,r.twQs,r.ol,Q⟩
structure PRRes where
 d:ℕ
 sh:L
 twQs:ℕ
 tw10:ℕ
 freeOpp:L
 ok:L
abbrev VM:=PRRes
def AQ:VM:=⟨0,K,0,0,K,K⟩
structure QsRes where
 d:ℕ
 l1:L
 twQs:ℕ
 vis0:L
 ok:L
abbrev VN:=QsRes
def A6(e b:At)(c a:ℕ):VN:=if F e 0 2 then⟨1,K,0,Q,Q⟩else if F b 0 2 then⟨1,K,0,Q,Q⟩else if F b 0 3 then⟨1,Q,0,Q,Q⟩else if F b 0 1&&F b 1 2 then⟨2,K,0,Q,Q⟩else if F b 0 1&&F b 1 3 then⟨2,Q,0,Q,Q⟩else if a==1 then if c==2 then⟨0,K,0,K,K⟩else⟨1,K,0,K,Q⟩else if a==2 then⟨1,K,1,K,Q⟩else if a==3 then⟨2,K,0,K,Q⟩else if a==4 then if c==2 then⟨0,K,0,K,K⟩else⟨2,K,1,K,Q⟩else⟨0,K,0,K,K⟩
def AR(k h:At)(j c:ℕ)(f:L)(g:ℕ)(a:ℕ)(e:L):VM:=let i:=if f then 3 else 2;let b (d1:ℕ) (tw10:ℕ) (v1:L) (nl1:L):VM:=if nl1==!f then⟨d1,K,a,tw10,v1,Q⟩else if !f then if F h 0 1 then⟨d1+1,K,a,tw10,v1,Q⟩else if F h 0 3 then⟨d1+1,Q,a,tw10,Q,Q⟩else AQ else if F h 1 0 then⟨d1+1,K,a,tw10,v1,Q⟩else if F h 1 2 then⟨d1+1,Q,a,tw10,Q,Q⟩else AQ;if F h i 0 then b (g+1) 0 e K else if F h i 1 then b (g+1) 0 e Q else if F k 3 1 then b (g+1) 0 e f else if c==1 then if j==2 then AQ else b (g+1) 0 K f else if c==2 then b (g+1) 1 K f else if c==3 then b (g+2) 0 K f else if c==4 then if j==2 then AQ else b (g+2) 1 K f else AQ
def Bo(f c:At)(g i a:ℕ)(b:L)(q:VN)(h:L):VM:=let e:=q.d+1;if !h then if F c 1 0 then⟨e+1,K,q.twQs,0,Q,Q⟩else if F c 1 2 then⟨e+1,Q,q.twQs,0,Q,Q⟩else if F c 3 2 then⟨e+g+1,Q,q.twQs,0,Q,Q⟩else if F c 3 0 then⟨e+g+1,K,q.twQs,0,Q,Q⟩else if b then⟨2,K,0,1,Q,Q⟩else if a>=7 then if(a==7||a==10)&&g==2 then AQ else⟨if a<=8 then 2 else 3,K,0,if a==8||a==10 then 1 else 0,Q,Q⟩else AQ else if F c 3 2 then⟨e+1,Q,q.twQs,0,q.vis0,Q⟩else if F c 3 0 then⟨e+1,K,q.twQs,0,Q,Q⟩else if F c 0 1&&F c 1 2 then⟨3,Q,0,0,Q,Q⟩else if F c 0 3&&F f 2 0&&F c 1 2 then⟨4,Q,0,0,Q,Q⟩else if F c 0 3&&F f 3 0&&F c 1 2 then⟨5,Q,0,0,Q,Q⟩else if b then⟨2,Q,0,1,K,Q⟩else if a==5||a==6 then if !F c 1 0||(!F f 2 0&&!F f 3 0)||(a==6&&g==2)then AQ else⟨(if F c 0 3 then 1 else 2)+1+(if F f 2 0 then 1 else 2)+3,Q,0,0,a==5,Q⟩else if a>=7 then if(a==7||a==10)&&g==2 then AQ else⟨if a<=8 then 2 else 3,Q,0,if a==8||a==10 then 1 else 0,K,Q⟩else AR f c i a Q e q.twQs Q
def Cp(b:At)(k:ℕ)(i:At)(l j h:ℕ)(e f a:L):VM:=if !F b 0 1&&!F b 0 3&&!F b 2 1&&!F b 2 3 then AQ else if a&&F b 0 3 then⟨1,Q,0,0,Q,Q⟩else if a&&F b 0 2&&F b 2 1 then⟨2,K,0,0,Q,Q⟩else if a&&F b 0 2&&F b 2 3 then⟨2,Q,0,0,Q,Q⟩else if F b 0 1 then⟨1,K,0,0,K,Q⟩else if F b 0 3 then⟨1,Q,0,0,Q,Q⟩else let q:=A6 b i k j;if !q.ok then AQ else let c:=((!q.l1&&f)||(q.l1&&!F i 3 2&&!F i 3 0))&&F b 2 1;if !(c||F b 2 3||F b 2 1)then AQ else let g:=if c then K else F b 2 3;if !q.l1 then⟨q.d+1,g,q.twQs,0,if g then q.vis0 else Q,Q⟩else Bo b i k l h e q g
def Bz(g b:At)(f i a:ℕ)(c:L)(q:VN)(h:L):VM:=let e:=q.d+1;if !h then if F b 0 1 then⟨e+1,K,q.twQs,0,Q,Q⟩else if F b 0 3 then⟨e+1,Q,q.twQs,0,Q,Q⟩else if F b 2 3 then⟨e+f+1,Q,q.twQs,0,Q,Q⟩else if F b 2 1 then⟨e+f+1,K,q.twQs,0,Q,Q⟩else AQ else if F b 2 3 then⟨e+1,Q,q.twQs,0,q.vis0,Q⟩else if F b 2 1 then⟨e+1,K,q.twQs,0,Q,Q⟩else if F b 0 1&&F b 1 3 then⟨3,Q,0,0,Q,Q⟩else if c&&F b 0 1 then⟨3,Q,0,1,K,Q⟩else if a==5||a==6 then if !F b 0 1||(!F g 2 0&&!F g 3 0)||(a==6&&f==2)then AQ else⟨(if F b 0 2 then 1 else 2)+1+(if F g 2 0 then 1 else 2)+3,Q,0,0,a==5,Q⟩else if a>=7 then if !F b 0 1||((a==7||a==10)&&f==2)then AQ else⟨if a<=8 then 3 else 4,Q,0,if a==8||a==10 then 1 else 0,K,Q⟩else AR g b i a K e q.twQs Q
def BW(c:At)(j:ℕ)(f:At)(k h i:ℕ)(e a:L):VM:=if F f 0 1&&(F c 0 2||(!Al f&&h !=0))then let q:=A6 c f j h;if !q.ok then AQ else if a&&F c 2 1 then⟨q.d+2,K,q.twQs,0,Q,Q⟩else if F c 2 3 then⟨q.d+2,Q,q.twQs,0,q.vis0,Q⟩else if F c 2 1 then⟨q.d+2,K,q.twQs,0,Q,Q⟩else AQ else let q:=A6 c f j h;if !q.ok then AQ else if !q.l1&&(!F c 2 3||a)&&F c 2 1&&F f 2 3 then⟨q.d+2,K,q.twQs,0,Q,Q⟩else let b:=((!q.l1&&!F f 2 3&&!F f 2 1)||(q.l1&&a))&&F c 2 1;if !(b||F c 2 3||F c 2 1)then AQ else let g:=if b then K else F c 2 3;if q.l1 then⟨q.d+1,g,q.twQs,0,if g then q.vis0 else Q,Q⟩else Bz c f j k i e q g
def Cq(c:At)(h:ℕ)(b:At)(j i g:ℕ)(f e a:L):VM:=if !F c 0 1&&!F c 0 3&&!F c 2 1&&!F c 2 3 then AQ else if !F b 0 1&&!F b 0 3&&!F b 2 1&&!F b 2 3 then AQ else if a&&F c 0 1&&F b 0 1&&F b 0 3 then⟨2,Q,0,0,Q,Q⟩else if a&&F c 0 1&&F b 0 1&&F c 0 3 then⟨2,Q,0,0,Q,Q⟩else if a&&F c 0 1&&F b 0 1&&F b 0 2&&F b 2 1 then⟨3,K,0,0,Q,Q⟩else if a&&F c 0 1&&F b 0 1&&F c 0 2&&F c 2 1 then⟨3,K,0,0,Q,Q⟩else if a&&F c 0 1&&F b 0 1&&F b 0 2&&F b 2 3 then⟨3,Q,0,0,Q,Q⟩else if a&&F c 0 1&&F b 0 1&&F c 0 2&&F c 2 3 then⟨3,Q,0,0,Q,Q⟩else if F c 0 1&&F b 0 1 then⟨2,K,0,0,K,Q⟩else if F c 0 1&&F b 0 3 then⟨2,Q,0,0,Q,Q⟩else if F c 0 3&&F b 0 1 then⟨2,Q,0,0,Q,Q⟩else if F c 0 3&&F b 2 3 then⟨2,Q,0,0,Q,Q⟩else if F c 0 3&&F b 2 1 then⟨2,K,0,0,Q,Q⟩else if F b 0 3&&F c 2 3 then⟨2,Q,0,0,Q,Q⟩else if F b 0 3&&F c 2 1 then⟨2,K,0,0,Q,Q⟩else if F c 0 1 then if e&&F b 2 1 then⟨h+2,K,0,0,Q,Q⟩else if F b 2 3 then⟨h+2,Q,0,0,Q,Q⟩else if F b 2 1 then⟨h+2,K,0,0,Q,Q⟩else AQ else if F c 0 3 then if F b 0 3 then⟨j+2,Q,0,0,Q,Q⟩else AQ else BW c h b j i g f e
def AI(h:At)(a0:L)(c0:ℕ)(c:At)(a1:L)(c1:ℕ)
 (g f:ℕ) (b e a:L):VM :=
 match a0,a1 with
 | false,false=>⟨0,K,0,0,K,Q⟩
 | false,true =>
  if !F c 0 1&&!F c 0 3&&!F c 2 1&&!F c 2 3 then AQ
  else if a&&F c 0 3 then⟨1,Q,0,0,Q,Q⟩
  else if a&&F c 0 2&&F c 2 1 then⟨2,K,0,0,Q,Q⟩
  else if a&&F c 0 2&&F c 2 3 then⟨2,Q,0,0,Q,Q⟩
  else if F c 0 1 then⟨1,K,0,0,K,Q⟩
  else if F c 0 3 then⟨1,Q,0,0,Q,Q⟩
  else if F c 2 3 then⟨c0+1,Q,0,0,Q,Q⟩
  else if F c 2 1 then⟨c0+1,K,0,0,Q,Q⟩
  else AQ
 | true,false=>Cp h c0 c c1 g f b e a
 | true,true=>Cq h c0 c c1 g f b e a
def Av{n:ℕ}(a:Z n)(q:Fin n)(b:ℕ):Prop:=(b=1/\a q Ab Ui)\/(b=2/\a q Ab Aa)\/(b=3/\a q Ab Ac/\a q Ac Ui)\/(b=4/\a q Ab Ac/\a q Ac Aa/\¬a q Ac Ui)
def Am{n:ℕ}(a:Z n)(q:Fin n)(b:ℕ):Prop:=(b=1/\a q Ui Ab)\/(b=2/\a q Ui Ac)\/(b=3/\(a q Ab Ac\/a q Ui Aa)/\a q Aa Ab)\/(b=4/\(a q Ab Ac\/a q Ui Aa)/\a q Aa Ac/\¬a q Aa Ab)\/(b=5/\a q Ui Aa/\a q Ac Ui/\¬a q Ab Ac)\/(b=6/\a q Ui Aa/\a q Ac Aa/\¬a q Ab Ac/\¬a q Ac Ui/\¬a q Aa Ab)\/(b=7/\a q Ab Ui)\/(b=8/\a q Ab Aa)\/(b=9/\a q Ab Ac/\a q Ac Ui)\/(b=10/\a q Ab Ac/\a q Ac Aa/\¬a q Ac Ui)
lemma Ee(b:L):b=Q\/b=K:=Bool.eq_false_or_eq_true b
lemma Jn(a b:L):(a=Q\/a=K)/\(b=Q\/b=K):=⟨Ee a,Ee b⟩
lemma Jo(a b c d:L):(a=Q\/a=K)/\(b=Q\/b=K)/\(c=Q\/c=K)/\(d=Q\/d=K):=⟨Ee a,Ee b,Ee c,Ee d⟩
lemma Cz{n:ℕ}(s:Uh n)(m:VH n):(Ag s m).1=m.s2:=rfl
lemma CF{n:ℕ}(s:Uh n)(m:VH n)(j:Fin n):(Ag s m).2 j=if j=m.tid then m.l2 else s.2 j:=by{simp[Ag,VD]}
lemma Ef{n:ℕ}{f:Z n}{S:Uh n->Prop}{g s:Uh n}{t:VI n}(h:H f g t s)(w:S g)(U:¬S s):∃k m o j,t=k++m::o/\H f g k j/\H f j (m::o) s/\S j/\¬S (Ag j m)/\∀i v u,k=i++v->H f g i u->S u:=by{induction t generalizing g with| nil=>{grind [H]} | cons m A P=>{obtain⟨a,b,c,r⟩:=h;by_cases x:S (Ag g m);{obtain⟨k,m',o,j,e,y,R,z,O,G⟩:=P r x;refine⟨m::k,m',o,j,by simp[e],⟨a,b,c,y⟩,R,z,O,λi v u q l=>?_⟩;cases i with| nil=>{exact l▸w} | cons _ _=>{obtain⟨rfl,hc'⟩:=List.cons.inj q;exact G _ v u hc' l.2.2.2}};{exact⟨[],m,A,g,rfl,rfl,⟨a,b,c,r⟩,w,x,λi _ u q l=>by cases i;exact l▸w;cases q⟩}}}
lemma EO{n:ℕ}{a:Z n}{k l:Uh n}{m:VI n}(h:H a k m l)(j:Fin n)(b g:L)(q:k.2 j=b)(v:l.2 j=g)(t:g=!b:=by simp):∃e x f u,m=e++x::f/\H a k e u/\H a u (x::f) l/\x.tid=j/\x.s1=u.1/\u.2 j=b/\x.l2=g/\a j (x.s1,b) (x.s2,g):=by{obtain⟨e,x,f,u,o,i,c,r,w,_⟩:=Ef (S:=λs=>s.2 j=b) h q (by grind [cases Bool]);have⟨_,_,_,_⟩:=c;exact⟨e,x,f,u,o,i,c,by grind [CF],by grind,r,by grind [cases Bool,CF],by grind [cases Bool,CF]⟩}
lemma JH{n:ℕ}{a:Z n}{j:VI n}{e:Uh n}{q:Fin n}(k:H a (K,D) j e)(l:e.2 q=Q)(h:∀t1 t2 u,j=t1++t2->H a (K,D) t1 u->H a u t2 e->u.1=K):a q Ab Ac:=by{obtain⟨f,x,g,u,i,b,c,_,_,_,_,_⟩:=EO k q K Q rfl l;have:=h f (x::g) u i b c;have:=h (f++[x]) g (Ag u x) (by simp[i]) (Aj b ⟨c.1,c.2.1,c.2.2.1,rfl⟩) c.2.2.2;grind [Cz]}
lemma IK{n:ℕ}{a:Z n}{q:Fin n}{l1 l2:L}(c:a q (K,l1) (Q,l2))(b:l1=Q->a q Ab Ac):∃k,1<=k/\Av a q k/\Am a q (k+6):=by{(cases l1<;>cases l2);{exact⟨1,by omega,by grind [Av],by grind [Am]⟩};{exact⟨2,by omega,by grind [Av],by grind [Am]⟩};{exact⟨3,by omega,by grind [Av],by grind [Am]⟩};{by_cases h:a q Ac Ui;{exact⟨3,by omega,by grind [Av],by grind [Am]⟩};{exact⟨4,by omega,by grind [Av],by grind [Am]⟩}}}
lemma KI{n:ℕ}{b:Z n}{o:VI n}{a:Uh n}(h:H b (K,D) o a)(g:a.1=Q)(f e:Fin n):(Al (I b f)=Q\/Al (I b e)=Q)\/∃(q:Fin n)(i:ℕ),q≠f/\q≠e/\Av b q i:=by{obtain⟨_,m,_,_,_,v,⟨_,_,_,_⟩,_,_,x⟩:=Ef (S:=λs=>s.1=K) h rfl (by simp[g]);obtain⟨k,_,w,_⟩:=IK (q:=m.tid) (l1:=m.l1) (l2:=m.l2) (by grind [cases Bool,Cz]) (λ_=>JH v (by grind) λl r u t g _=>x l r u t g);by_cases j:m.tid=f;left;left;subst j;grind [Av,Al,F,A9,AA];by_cases c:m.tid=e;left;right;subst c;grind [Av,Al,F,A9,AA];exact Ae ⟨m.tid,k,j,c,w⟩}
lemma Hz{n:ℕ}{f:Z n}{tr:VI n}{g:Uh n}(P:H f (K,D) tr g){l i:Fin n}(ad:l≠i)(R:(g.1=Q\/g.2 l=Q)/\g.2 i=K)(O:¬f l Ab Ac)(t:¬f l Ab Ui)(r:¬f l Ab Aa)(y:¬f i Ab Ui)(w:¬f i Ac Ab)(z:¬f i Ac Ui)(G:¬f i Aa Ab)(A:¬f i Aa Ui):∃(q:Fin n)(j:ℕ),q≠l/\q≠i/\7<=j/\Am f q j:=by{have o:∀{u v:Uh n}{t':VI n},H f u t' v->u.2 i=Q->v.2 i=Q:=by{intro u v t' ht;induction t' generalizing u with| nil=>{grind [H]} | cons x xs ih=>{obtain⟨_,_,_,hr⟩:=ht;exact λ_=>ih hr (by have:=Jo x.s1 x.s2 x.l1 x.l2;grind [CF])}};obtain⟨_,m,_,U,_,X,⟨a,b,c,_⟩,_,no,hv⟩:=Ef (S:=λs=>(s.1=K/\s.2 l=K)\/s.2 i=Q) P (Uf ⟨rfl,rfl⟩) (by grind);have l1:U.2 i=K:=by{cases h:U.2 i;rfl;exact(no (Ae (o (t':=[m]) ⟨a,b,c,rfl⟩ h))).elim};have:=Jn m.s2 m.l2;obtain⟨k,_,_,Y⟩:=IK (q:=m.tid) (l1:=m.l1) (l2:=m.l2) (by grind [Cz,CF]) (λ_ => JH X (by grind) λV t2 u e h1 _=>by have:=hv V t2 u e h1;have:=Ee (u.2 i);grind);exact⟨m.tid,k+6,by grind [Cz,CF],by grind [Cz,CF],by omega,Y⟩}
lemma HT{n:ℕ}{a:Z n}{tr:VI n}{g:Uh n}(aq:H a (K,D) tr g){f b:Fin n}(aT:f≠b){c:L}(aD:(g.1=Q/\g.2 b=c)\/(g.1=K/\g.2 f=Q))(ao:¬a f Ab Ac)(ag:¬a f Ab Ui)(af:¬a f Ab Aa)(av:¬a f Ui Ac)(ai:¬a f Aa Ac)(ay:¬a b (Q,!c) Ab)(as:¬a b (Q,!c) Ac)(au:¬a b (Q,!c) Ui)(ax:¬a b (Q,!c) Aa)(aH:c=K->¬(a b Ab Ac/\a b Ac Ui))(az:c=K->¬(a b Ab Aa/\a f Ui Ab/\a b Ac Ui))(am:c=K->¬(a b Ab Aa/\a f Aa Ab/\a b Ac Ui))(aE:c=Q->¬(a b Ab Ac/\a b Ac Aa))(P:c=K->¬a b Ab Ui)(R:c=Q->¬a b Ab Aa):∃(q:Fin n)(o:ℕ),q≠f/\q≠b/\Am a q o/\((o=5\/o=6)->a b (K,!c) (K,c)/\(a f Ui Ab\/a f Aa Ab)):=by{let A:=∃(q:Fin n)(k:ℕ),q≠f/\q≠b/\Am a q k /\ ((k=5\/k=6)->a b (K,!c) (K,c)/\(a f Ui Ab\/a f Aa Ab));have r k {q} (i:q≠f) (j:q≠b) (w:Am a q k) (h:k≠5/\k≠6:=by omega):A:=⟨q,k,i,j,w,by omega⟩;have G {q l1 l2} (i:q≠f) (j:q≠b) (hm:a q (K,l1) (Q,l2)) (h:l1=Q->a q Ab Ac):A:=by{obtain⟨k,_,_,w⟩:=IK hm h;exact r (k+6) i j w};let sm:=c=K/\¬a b Ab Ac/\¬a f Ui Ab/\¬a f Aa Ab;let St (s:Uh n):=(s.1=K/\s.2 f=K/\(sm->s.2 b=K))\/(s.1=Q/\s.2 b=!c);obtain⟨ta,m,_,st,_,ha,⟨ms,ml,hU,_⟩,hs,no,hv⟩:=Ef (S:=St) aq (Uf ⟨rfl,rfl,λ_=>rfl⟩) (by grind [cases Bool]);have t {t1 t2 u} (e:ta=t1++t2) (h:H a (K,D) t1 u) (hu:u.1=Q):u.2 b=!c:=by{have:=hv t1 t2 u e h;grind};(have Y {pr st'} {m':VH n} (hp:H a (K,D) pr st') (i:m'.tid≠f) (j:m'.tid≠b) (ml':m'.l1=st'.2 m'.tid) (mU:a m'.tid (Q,m'.l1) (K,m'.l2)):A:=by{(cases l1:m'.l1<;>rw[l1]at mU);({cases l2:m'.l2<;>rw[l2]at mU;exact r 1 i j (by grind [Am]);exact r 2 i j (by grind [Am])});{have X (h:a m'.tid Ab Ac\/a m'.tid Ui Aa):A:=by{by_cases al:a m'.tid Aa Ab;exact r 3 i j (by grind [Am]);exact r 4 i j (by have:=Ee m'.l2;grind [Am])};obtain⟨_,x,_,_,_,_,_,_,_,_,_,O⟩:=EO hp m'.tid K Q rfl (ml'.symm.trans l1);(cases x1:x.s1<;>cases x2:x.s2<;>rw[x1,x2]at O);exact X (Uf O);{exact r 8 i j (by grind [Am])};{exact r 2 i j (by grind [Am])};exact X (Ae O)}});have:=Jo m.s1 m.s2 m.l1 m.l2;have i:m.tid≠f:=by{grind [cases Bool,Cz,CF]};have j:m.tid≠b:=λe=>by{subst e;by_cases U:st.2 m.tid=Q;{obtain⟨p1,x,_,u,aA,l,_,_,_,_,_,_⟩:=EO ha m.tid K Q rfl U;have:u.1=Q->u.2 m.tid=!c:=t aA l;have:=Jn x.s1 x.s2;grind [cases Bool,Cz,CF]};{have:=Ee (st.2 m.tid);grind [cases Bool,Cz,CF]}};cases s1:m.s1;({have s2:m.s2=Q:=by{grind [cases Bool,Cz,CF]};rw[s1,s2]at hU;have ae:st.2 b=c:=by{have:=Ee (st.2 b);grind [cases Bool,Cz,CF]};cases l1:m.l1;exact G i j hU (by simp[l1]);obtain⟨p1,x,_,u,U,l,ab,_,_,_,_,O⟩:=EO ha m.tid K Q rfl (by grind);(cases x1:x.s1<;>cases x2:x.s2<;>rw[x1,x2]at O);exact G i j hU λ_=>O;{exact r 8 i j (by grind [Am])};{exact r 2 i j (by grind [Am])};{have us:u.1=Q:=by{grind};have ap:u.2 b=!c:=t U l us;obtain⟨q1,y,_,v,hq,ar,hy,vs,_,_⟩:=Ef (S:=λs=>s.1=Q) ab us (by grind);have⟨_,_,_,_⟩:=hy;have:=Jo y.s1 y.s2 y.l1 y.l2;have vp:=Aj l ar;have aP:v.2 b=!c:=t (by rw[U,hq,append_assoc]) vp vs;by_cases y0:y.tid=f;{have V:a f Ui Ab\/a f Aa Ab:=by{grind [Cz]};have aa:a b (K,!c) (K,c):=by{obtain⟨r1,z,r2,w,hr,aj,hz,_,_,_,_,_⟩:=EO ab b (!c) c ap ae;have:(Ag w z).1=Q->(Ag w z).2 b=!c := t (t2:=r2) (by rw[U,hr];simp[append_assoc]) (Aj (tr2:=[z]) (Aj l aj) ⟨hz.1,hz.2.1,hz.2.2.1,rfl⟩);have:=Jn z.s1 z.s2;grind [cases Bool,Cz,CF]};by_cases aw:a m.tid Ab Ac;exact G i j hU λ_=>aw;by_cases aQ:a m.tid Ac Ui;exact⟨m.tid,5,i,j,by grind [Am],λ_=>⟨aa,V⟩⟩;by_cases al:a m.tid Aa Ab;exact r 3 i j (by grind [Am]);exact⟨m.tid,6,i,j,by grind [Am],λ_=>⟨aa,V⟩⟩};{exact Y vp y0 (by grind [cases Bool,Cz]) hy.2.1.symm (by grind [Cz])}}});{exact Y ha i j ml.symm (by grind [cases Bool,Cz,CF])}}
lemma Fp{n:ℕ}{P:Z n}{d a:L}(p:VJ n P d)
 (c:p.kind.activeBit=T a) {s:Uh n} (e:s.1=d) (h:s.2 p.tid=a) :
 ∃tr:VI n,tr.length=p.kind.cost/\H P s tr (!d,s.2)/\∀m∈tr,m.tid=p.tid:=by
 have g:update s.2 p.tid a=s.2:=by funext j;grind [Function.update_apply]
 have b:=p.valid;cases f:p.kind<;>rw[f]at b<;>simp[PumpKind.activeBit,f]at c<;>subst c
 all_goals first
  | exact⟨[⟨p.tid,d,_,!d,_⟩],rfl,⟨e,h,b,Vm rfl g⟩,by simp⟩
  | exact⟨[⟨p.tid,d,_,_,_⟩,⟨p.tid,_,_,!d,_⟩],rfl,
   ⟨e,h,b.1,rfl,by simp[Ag],b.2,Vm rfl (by simp[Ag,Function.update_idem,g])⟩,by simp⟩
structure StageState {n : ℕ} (U : Z n) (i0 i1 : Fin n) (d : ℕ)
 (sh l0 l1:L) (qOpt:Ug (Fin n)) (only01 vis0 vis1:L):Prop where
 build:∃(lu:Fin n->L) (tr1:VI n),
  H U (false,λ_=>false) tr1 (sh,lu)/\tr1.length=d /\
  lu i0=l0/\lu i1=l1 /\
  (∀j,j≠i0->j≠i1->T j≠qOpt->lu j=false) /\
  (∀q,qOpt=T q->q≠i0/\q≠i1/\lu q=true) /\
  (only01=true->∀m∈tr1,m.tid=i0\/m.tid=i1) /\
  (vis0=true->∀(S:Ue (Fin n)) (lv:Fin n->L),
   (∀j∈S,j≠i0/\j≠i1/\lu j≠lv j/\U j (false,lu j) (false,lv j)) ->
   ∃tr',H U (false,λ_=>false) tr' (sh,Ad S lv lu)/\tr'.length=d+S.card) /\
  (vis1=true->∀(S:Ue (Fin n)) (lv:Fin n->L),
   (∀j∈S,j≠i0/\j≠i1/\lu j≠lv j/\U j (true,lu j) (true,lv j)) ->
   ∃tr',H U (false,λ_=>false) tr' (sh,Ad S lv lu)/\tr'.length=d+S.card)
abbrev VO{n:ℕ}:=@StageState n
section c4a_S3
variable {n : ℕ} {U : Z n} {i0 i1 q q1 q2 : Fin n} {c0 c1 w k d d' u v : ℕ}
 {a b g h03 sh l0 l1 ns nl nl0 nl1 a0 a1 o o1 o2 v0 v0' v1 v1' f c:L} {qO:Ug (Fin n)} {qr:VN}
 {α : Type} {ok:α->L} {P:α->Prop} {t e:α}
lemma Eg(h:c=Q->ok t=Q->P t)(i:c=K->ok e=Q->P e) :
 ok (if c=Q then t else e)=Q->P (if c=Q then t else e):=by cases c;exact i rfl;exact h rfl
lemma Dr(h:c=Q->ok t=Q->P t)(i:ok e=Q->P e):ok (if c=Q then t else e)=Q->P (if c=Q then t else e):=Eg h λ_=>i
lemma BT(i:c=Q->P t)(j:ok e=Q->P e):ok (if c=Q then t else e)=Q->P (if c=Q then t else e):=Dr (λh _=>i h) j
lemma BR(j:c=K->ok e=Q->P e)(i:ok t=K:=by rfl) :
 ok (if c=Q then t else e)=Q->P (if c=Q then t else e):=Eg (λ_ h=>Uk (i▸h)) j
lemma JI{i:Prop}[Decidable i](j:i->ok t=Q->P t)(l:ok e=Q->P e) :
 ok (if i then t else e)=Q->P (if i then t else e):=by by_cases h:i<;>simp[h];exact j h;exact l
lemma Ie(h:(a&&b)=Q):a=Q:=(UU.mp h).1
lemma Hp(h:(a&&b)=Q):b=Q:=(UU.mp h).2
lemma CA(i:a=Q->b=Q->P t)(j:ok e=Q->P e):ok (if(a&&b)=Q then t else e)=Q->P (if(a&&b)=Q then t else e):=BT (λh=>i (Ie h) (Hp h)) j
lemma G0(i:a=Q->b=Q->c=Q->P t)(j:ok e=Q->P e):ok (if(a&&b&&c)=Q then t else e)=Q->P (if(a&&b&&c)=Q then t else e):=CA (λh=>i (Ie h) (Hp h)) j
lemma If(i:a=Q->b=Q->c=Q->f=Q->P t)(j:ok e=Q->P e):ok (if(a&&b&&c&&f)=Q then t else e)=Q->P (if(a&&b&&c&&f)=Q then t else e):=G0 (λh=>i (Ie h) (Hp h)) j
lemma KV(i:a=Q->b=Q->c=Q->f=Q->g=Q->P t)(j:ok e=Q->P e):ok (if(a&&b&&c&&f&&g)=Q then t else e)=Q->P (if(a&&b&&c&&f&&g)=Q then t else e):=If (λh=>i (Ie h) (Hp h)) j
lemma KJ{w:ℕ}{c:L}{i:α}{f:ℕ->ℕ->α}
 (j:∀m,1<=m->m<=4->(w==m)=Q ->
  ok (f (if m<=2 then 1 else 2) (if m=2\/m=4 then 1 else 0))=Q ->
  P (f (if m<=2 then 1 else 2) (if m=2\/m=4 then 1 else 0)))
 (l:ok i=K:=by rfl) :
 let r:=if(w==1)=Q then(if c=Q then i else f 1 0)else if(w==2)=Q then f 1 1
  else if(w==3)=Q then f 2 0 else if(w==4)=Q then(if c=Q then i else f 2 1)else i
 ok r=Q->P r :=
 Dr (λh=>BR (λ_=>j 1 (by omega) (by omega) h) l) <| Dr (j 2 (by omega) (by omega)) <|
  Dr (j 3 (by omega) (by omega)) <| Dr (λh=>BR (λ_=>j 4 (by omega) (by omega) h) l) λh=>Uk (l▸h)
lemma Fd{h:Ua n}{tr:VI n}(l:H U (K,D) tr (b,h))(y:tr.length=d)(S:Ub n)(i:Ua n)(x:∀j∈S,j≠i0/\j≠i1/\h j≠i j/\U j (b,h j) (b,i j)):∃t',H U (K,D) t' (b,Ad S i h)/\t'.length=d+S.card:=by{rcases BG (P:=U) b S i h λj m=>(x j m).2.2.2 with⟨s,r,ht'⟩;exact⟨tr++s,Aj l ht',by simp[y,r]⟩}
lemma BM(h:VO U i0 i1 d sh l0 l1 qO o1 v0 v1)(r:o2=Q->o1=Q:=by simp[A9])(h0:v0'=Q->v0=Q:=by simp[A9])(h1:v1'=Q->v1=Q:=by simp[A9]):VO U i0 i1 d sh l0 l1 qO o2 v0' v1':=by{obtain⟨m,l,a,b,c,d',e,f,g,i,j⟩:=h.build;exact⟨m,l,a,b,c,d',e,f,λx=>g (r x),λx=>i (h0 x),λx=>j (h1 x)⟩}
lemma Hq(U:Z n)(i0 i1:Fin n):VO U i0 i1 0 K K K Uj Q Q K :=
 ⟨⟨D,[],rfl,rfl,rfl,rfl,λ_ _ _ _=>rfl,by simp,by simp,λ_=>Fd (i0:=i0) (i1:=i1) (tr:=[]) rfl rfl,by simp⟩⟩
lemma IL{O:ℕ}(h:VO U i0 i1 d sh l0 l1 qO o1 v0 v1)(hs:∀i,i i0=l0->i i1=l1->∃s lu',H U (sh,i) s (ns,lu')/\s.length=O/\lu' i0=nl0/\lu' i1=nl1/\(∀j,j≠i0->j≠i1->lu' j=i j)/\∀m∈s,m.tid=i0\/m.tid=i1):VO U i0 i1 (d+O) ns nl0 nl1 qO o1 (v0||!ns) (v1||ns):=by{obtain⟨i,tr,ht,hl,h0,h1,hn,hq,ho,Y,V⟩:=h.build;obtain⟨s,lu',r,l,h0',h1',R,z⟩:=hs i h0 h1;have hv (b:L) (hb:((if b then v1 else v0)||(b==ns))=Q) (S:Ub n) (lv:Ua n) (G:∀j∈S,j≠i0/\j≠i1/\lu' j≠lv j/\U j (b,lu' j) (b,lv j)):∃t',H U (K,D) t' (ns,Ad S lv lu')/\t'.length=d+O+S.card:=by{simp only[or_eq_true,Vp]at hb;obtain y|rfl:=hb;{have hS':∀j∈S,j≠i0/\j≠i1/\i j≠lv j/\U j (b,i j) (b,lv j):=λj hj=>by{obtain⟨a,c,e,f⟩:=G j hj;rw[R j a c]at e f;exact⟨a,c,e,f⟩};obtain⟨t',ht',hl'⟩:=(by cases b;exact Y y S lv hS';exact V y S lv hS':∃t',H U (K,D) t' (sh,Ad S lv i)/\t'.length=d+S.card);exact⟨t'++s,Aj ht' (Cn r λm hm A=>(z m hm).elim (G m.tid A).1 (G m.tid A).2.1),by simp[hl',l];omega⟩};{exact Fd (i0:=i0) (i1:=i1) (Aj ht r) (by simp[hl,l]) S lv G}};exact⟨⟨lu',tr++s,Aj ht r,by simp[hl,l],h0',h1',λj a b c=>(R j a b).trans (hn j a b c),λx X=>by obtain⟨a,b,c⟩:=hq x X;exact⟨a,b,(R x a b).trans c⟩,λh' x X=>(U8.mp X).elim (ho h' x) (z x),λh=>hv K (by grind [cases Bool]),λh=>hv Q (by grind [cases Bool])⟩⟩}
lemma DB(i:i0≠i1)(h:VO U i0 i1 d sh l0 l1 qO o1 v0 v1)(x:U i0 (sh,l0) (ns,nl0)) :
 VO U i0 i1 (d+1) ns nl0 l1 qO o1 (v0||!ns) (v1||ns) :=
 IL h λs r m=>⟨[⟨i0,sh,l0,ns,nl0⟩],update s i0 nl0,⟨rfl,r,x,rfl⟩,rfl,by simp,by simp[i.symm,m],λj l _=>by simp[l],by simp⟩
lemma JJ(i:i0≠i1)(h:VO U i0 i1 d sh l0 l1 qO o1 v0 v1)(x:U i1 (sh,l1) (ns,nl1)) :
 VO U i0 i1 (d+1) ns l0 nl1 qO o1 (v0||!ns) (v1||ns) :=
 IL h λs r m=>⟨[⟨i1,sh,l1,ns,nl1⟩],update s i1 nl1,⟨rfl,m,x,rfl⟩,rfl,by simp[i,r],by simp,λj _ l=>by simp[l],by simp⟩
lemma CX(i:i0≠i1)(j:F (I U i0) u v=Q)(h:VO U i0 i1 d (A9 u).1 (A9 u).2 l1 qO o v0 v1):VO U i0 i1 (d+1) (A9 v).1 (A9 v).2 l1 qO o (v0||!(A9 v).1) (v1||(A9 v).1):=DB i h (AA.mp j)
lemma DG(i:i0≠i1)(j:F (I U i1) u v=Q)(h:VO U i0 i1 d (A9 u).1 l0 (A9 u).2 qO o v0 v1):VO U i0 i1 (d+1) (A9 v).1 l0 (A9 v).2 qO o (v0||!(A9 v).1) (v1||(A9 v).1):=JJ i h (AA.mp j)
lemma JK(h:VO U i0 i1 d sh l0 l1 qO o1 v0 v1){p:VJ n U sh}{a:L}(l:p.kind.activeBit=T a)(r:(p.tid=i0/\l0=a)\/(p.tid=i1/\l1=a)):VO U i0 i1 (d+p.kind.cost) (!sh) l0 l1 qO o1 (v0||sh) (v1||!sh):=by{simpa using IL (ns:=!sh) (nl0:=l0) (nl1:=l1) h λj z x=>by{obtain⟨y,G,i,id⟩:=Fp p l (s:=(sh,j)) rfl (by grind);exact⟨y,j,i,G,z,x,λ_ _ _=>rfl,λm A=>by rw[id m A];exact r.imp And.left And.left⟩}}
lemma G1(l:q≠i0)(x:q≠i1){i:Ua n}{s:VI n}
 (m:H U (K,D) s (ns,update i q nl)) (r:s.length=d)
 (z:i i0=l0) (y:i i1=l1) (A:∀j,j≠i0->j≠i1->i j=K) :
 VO U i0 i1 d ns l0 l1 (if nl then T q else Uj) K (!ns) ns :=
 ⟨⟨update i q nl,s,m,r,by simp[l.symm,z],by simp[x.symm,y],
  λj a b c=>by grind [cases Bool,Function.update_apply],
  λq' h=>by grind [cases Bool,Function.update_apply],by simp,
  λh=>by cases ns;exact Fd m r;simp at h,λh=>by cases ns;simp at h;exact Fd m r⟩⟩
lemma Ga(i:q≠i0)(l:q≠i1)(h:VO U i0 i1 d sh l0 l1 Uj o v0 v1)(z:U q (sh,K) (ns,nl)):VO U i0 i1 (d+1) ns l0 l1 (if nl then T q else Uj) K (!ns) ns:=by{obtain⟨G,A,r,s,y,x,m,_,_,_,_⟩:=h.build;exact G1 i l (Aj (tr2:=[⟨q,sh,K,ns,nl⟩]) r ⟨rfl,m q i l (by simp),z,rfl⟩) (by simp[s]) y x λj a b=>m j a b (by simp)}
lemma IM(i:q≠i0)(l:q≠i1)(h:VO U i0 i1 d sh l0 l1 Uj o v0 v1)(r:U q (sh,K) (sh,Q))(m:U q (sh,Q) (ns,nl)):VO U i0 i1 (d+2) ns l0 l1 (if nl then T q else Uj) K (!ns) ns:=by{obtain⟨G,O,x,y,A,z,s,_,_,_,_⟩:=h.build;exact G1 i l (Aj (t:=(ns,update G q nl)) (tr2:=[⟨q,sh,K,sh,Q⟩,⟨q,sh,Q,ns,nl⟩]) x ⟨rfl,s q i l (by simp),r,rfl,by simp[Ag],m,Vm rfl (by simp[Ag,Function.update_idem])⟩) (by simp[y]) A z λj a b=>s j a b (by simp)}
lemma J1(r:q≠i0)(s:q≠i1)(h:VO U i0 i1 d Q l0 l1 Uj Q v0 v1)(l:U q Ab Ac)(i:U q Aa (K,nl)):VO U i0 i1 (d+2) K l0 l1 (if nl then T q else Uj) K Q K:=by{obtain⟨z,Y,y,G,X,R,O,_,A,_,_⟩:=h.build;have x f:Ad ({q}:Ue _) (λ_=>Q) f=update f q Q:=by{funext j;grind [Ad,Function.update_apply]};have ht':=Cn (S:={q}) (tgt:=λ_=>Q) y λm V hq=>by{have:=A rfl m V;grind};rw[x,x]at ht';exact G1 r s (Aj (t:=(K,update z q nl)) (tr2:=[⟨q,Q,Q,K,nl⟩]) (Aj (tr1:=[⟨q,K,K,K,Q⟩]) ⟨rfl,rfl,l,rfl⟩ ht') ⟨rfl,by simp,i,Vm rfl (by simp[Ag,Function.update_idem])⟩) (by simp[G]) X R λj a b=>O j a b (by simp)}
lemma HU(h:VO U i0 i1 d sh l0 l1 qO o v0 v1):VO U i0 i1 d sh l0 l1 qO o (if sh then v0 else Q) (if sh then Q else v1):=by{obtain⟨z,x,i,j,y,s,r,G,A,m,l⟩:=h.build;cases sh;exact⟨⟨z,x,i,j,y,s,r,G,A,λ_=>Fd i j,l⟩⟩;exact⟨⟨z,x,i,j,y,s,r,G,A,m,λ_=>Fd i j⟩⟩}
lemma HG(s:w≠0->q1≠i0/\q1≠i1/\Av U q1 w)(i:VO U i0 i1 d K l0 l1 Uj o v0 v1){m:ℕ}(h:(w==m)=Q)(x:1<=m):VO U i0 i1 (d+if m<=2 then 1 else 2) Q l0 l1 (if(if m=2\/m=4 then 1 else 0)=1 then T q1 else Uj) K K Q:=by{have:=Vp.mp h;subst w;obtain⟨a,b,r⟩:=s (by omega);obtain⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,j,l⟩|⟨rfl,j,l,_⟩:=r <;> first|(simpa using Ga a b i e)|(simpa using IM a b i j l)}
lemma HH(h i:At)(c0 w:ℕ):(A6 h i c0 w).twQs=0\/(A6 h i c0 w).twQs=1:=by{grind (splits:=20) [A6]}
lemma J2{i h:At}{c0 w:ℕ}(j:(A6 i h c0 w).l1=Q):let q:=A6 i h c0 w;q.twQs=0/\q.vis0=Q/\(F h 0 3=Q\/F h 0 1=Q/\F h 1 3=Q):=by{grind (splits:=20) [A6]}
lemma J3{i h:At}{c0 w:ℕ}(j:(A6 i h c0 w).ok=Q)(r:(A6 i h c0 w).l1=K)(m:F h 0 1=Q\/F h 0 3=Q)(l:(F h 0 1&&(F i 0 2||(!Al h&&(w !=0))))=K):let q:=A6 i h c0 w;q.twQs=0/\q.vis0=Q/\(F i 0 2=Q\/F h 0 2=Q\/F h 0 1=Q/\F h 1 2=Q):=by{grind (splits:=20) [A6,Al]}
lemma Kn{f:L->VM}{P:VM->Prop}{i:L}{j:ℕ}
 (l:(i||F (I U i0) 2 3||F (I U i0) 2 1)=Q)
 (m:i=Q->F (I U i0) 2 1=Q)
 (k:∀h,(h=K->F (I U i0) 2 1=Q)->(h=Q->F (I U i0) 2 3=Q) ->
  U i0 Ui (h,Q) ->
  (if c=Q then⟨d,h,j,0,if h then v0 else Q,Q⟩else f h).ok=Q ->
  P (if c=Q then⟨d,h,j,0,if h then v0 else Q,Q⟩else f h)) :
 let h:=if i then K else F (I U i0) 2 3
 (if c=Q then⟨d,h,j,0,if h then v0 else Q,Q⟩else f h).ok=Q ->
 P (if c=Q then⟨d,h,j,0,if h then v0 else Q,Q⟩else f h) :=
 k _ (by grind [cases Bool]) (by grind [cases Bool]) (by grind [cases Bool,F,A9,AA])
abbrev Gb(U:Z n)(im imo q1:Fin n)(a:L)(s:VL):Prop:=VO U im imo s.d s.sh a s.ol (if s.twQs=1 then T q1 else Uj) false false false
abbrev EE(U:Z n)(i0 i1 q1 q2:Fin n)(a0 a1:L)(k:ℕ)(p:VM):Prop:=∃qO,VO U i0 i1 p.d p.sh a0 a1 qO false (if p.sh then p.freeOpp else true) (if p.sh then true else p.freeOpp)/\((p.twQs=1/\qO=T q1)\/(p.tw10=1/\qO=T q2)\/(p.twQs=0/\p.tw10=0/\(qO=Uj\/(qO=T q2/\k=6))))
lemma Bf{twQ tw1:ℕ}(h:VO U i0 i1 d sh a0 a1 (if twQ=1 then T q1 else if tw1=1 then T q2 else Uj) o v0 v1)(i:(twQ=0/\tw1=0)\/(twQ=1/\tw1=0)\/(twQ=0/\tw1=1):=by simp)(hd:d=d':=by omega)(hv0:(if sh then f else Q)=Q->v0=Q:=by first|simp[A9]|(cases sh<;>simp[A9]))(hv1:(if sh then Q else f)=Q->v1=Q:=by first|simp[A9]|(cases sh<;>simp[A9])):EE U i0 i1 q1 q2 a0 a1 k ⟨d',sh,twQ,tw1,f,Q⟩:=by{refine⟨_,hd▸BM h (by simp) hv0 hv1,?_⟩;obtain⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩:=i<;>simp}
lemma E6(j:qr.twQs=0\/qr.twQs=1)
 (h:VO U i0 i1 d sh a0 a1 (if qr.twQs=1 then T q1 else Uj) o v0 v1)
 (i:d=d':=by omega)
 (hv0:(if sh then f else Q)=Q->v0=Q:=by first|simp[A9]|(cases sh<;>simp[A9]))
 (hv1:(if sh then Q else f)=Q->v1=Q:=by first|simp[A9]|(cases sh<;>simp[A9])) :
 EE U i0 i1 q1 q2 a0 a1 k ⟨d',sh,qr.twQs,0,f,Q⟩ :=
 Bf (tw1:=0) (by simpa using h) (by omega) i hv0 hv1
lemma E7(j:i0≠i1)(i:VO U i0 i1 d K l0 K Uj o v0 v1)
 (y:w≠0->q1≠i0/\q1≠i1/\Av U q1 w) (c0:ℕ) :
 (B3 (I U i1) d c0 w).ok=Q ->
  Gb U i0 i1 q1 l0 (B3 (I U i1) d c0 w)/\(B3 (I U i1) d c0 w).sh=Q:=by
 let l (r:VL):=Gb U i0 i1 q1 l0 r/\r.sh=Q
 change(B3 (I U i1) d c0 w).ok=Q->l (B3 (I U i1) d c0 w)
 repeat first
  | refine BT (λh=>⟨BM (DG j h i),rfl⟩) ?_
  | refine CA (λa b=>⟨BM (DG j b (DG j a i)),rfl⟩) ?_
 exact KJ (P:=l) (f:=λd' x=>S1Res.mk (d+d') Q x K Q) λm s _ h _=>⟨BM (HG y i h s),rfl⟩
lemma KW(l:i0≠i1)(z:w≠0->q1≠i0/\q1≠i1/\Av U q1 w)
 (j:VO U i0 i1 d K K l1 Uj o v0 v1) (c0:ℕ)
 (r:l1=Q->F (I U i0) 0 2=Q\/((!Al (I U i1))=Q/\w≠0)) :
 let q:=A6 (I U i0) (I U i1) c0 w
 q.ok=Q->VO U i0 i1 (d+q.d) Q K (if l1 then Q else q.l1)
  (if q.twQs=1 then T q1 else Uj) (o&&q.vis0) (q.vis0&&v0) Q:=by
 let i (q:VN):=VO U i0 i1 (d+q.d) Q K (if l1 then Q else q.l1)
  (if q.twQs=1 then T q1 else Uj) (o&&q.vis0) (q.vis0&&v0) Q
 change(A6 (I U i0) (I U i1) c0 w).ok=Q->i (A6 (I U i0) (I U i1) c0 w)
 refine Eg (P:=i) (λh _=>by dsimp only[i];cases l1<;>exact BM (CX l h j)) λs=>?_
 have g (hc:Al (I U i1)=Q):l1=K:=by grind [cases Bool]
 repeat first
  | refine BT (λh=>by cases g (by simp[Al,h]);exact BM (DG l h j)) ?_
  | refine CA (λa b=>by cases g (by simp[Al,a,b]);exact BM (DG l b (DG l a j))) ?_
 exact KJ (P:=i) (f:=λd' y=>QsRes.mk d' K y K Q) λm x _ h _=>by clear g r;cases l1<;>simpa[i]using HG z j h x
structure c4a_PCtx (U : Z n) (i0 i1 q1 q2 : Fin n) (c0 c1 w k : ℕ) (h03 : L) where
 hne:i0≠i1
 p0:VJ n U false
 hp0_tid:p0.tid=i0
 hp0_a:p0.kind.activeBit=T true
 hp0_c:p0.kind.cost=c0
 hq_qs:w≠0->q1≠i0/\q1≠i1/\Av U q1 w
 hq_10:k≠0->q2≠i0/\q2≠i1/\Am U q2 k
 hq_03:h03=true->q2≠i0/\q2≠i1/\U q2 (false,false) (true,true)
section c4a_P
variable (C : c4a_PCtx U i0 i1 q1 q2 c0 c1 w k h03)
include C
lemma c4a_PCtx.s0(i:F (I U i0) u v=Q)(h:VO U i0 i1 d (A9 u).1 (A9 u).2 l1 qO o v0 v1):VO U i0 i1 (d+1) (A9 v).1 (A9 v).2 l1 qO o (v0||!(A9 v).1) (v1||(A9 v).1):=CX C.hne i h
lemma c4a_PCtx.s1(i:F (I U i1) u v=Q)(h:VO U i0 i1 d (A9 u).1 l0 (A9 u).2 qO o v0 v1):VO U i0 i1 (d+1) (A9 v).1 l0 (A9 v).2 qO o (v0||!(A9 v).1) (v1||(A9 v).1):=DG C.hne i h
lemma c4a_PCtx.fp(h:VO U i0 i1 d K Q l1 qO o v0 v1) :
 VO U i0 i1 (d+c0) Q Q l1 qO o v0 Q:=by simpa[C.hp0_c]using JK h C.hp0_a (Uf ⟨C.hp0_tid,rfl⟩)
lemma c4a_PCtx.rq0(h:qr=A6 (I U i0) (I U i1) c0 w)(i:(!qr.ok)=K):VO U i0 i1 qr.d Q K qr.l1 (if qr.twQs=1 then T q1 else Uj) qr.vis0 qr.vis0 Q:=by{simpa[<-h]using KW C.hne C.hq_qs (Hq U i0 i1) c0 (by simp) (by rw[<-h];grind [cases Bool])}
lemma c4a_PCtx.m03(h:VO U i0 i1 d K K a1 Uj o v0 v1)(i:h03=Q)(l:U i0 Ui (ns,Q))(j:(if ns then f else Q)=Q->(!ns)=Q:=by simp):EE U i0 i1 q1 q2 Q a1 k ⟨d+2,ns,0,1,f,Q⟩:=by{obtain⟨a,b,m⟩:=C.hq_03 i;exact Bf (twQ:=0) (tw1:=1) (by simpa using DB C.hne (Ga a b h m) l) (by simp) rfl (by simpa using j) (by simp)}
lemma c4a_PCtx.mA10(s:VO U i0 i1 d Q Q l1 Uj Q Q Q):(AR (I U i0) (I U i1) c1 k l1 d 0 Q).ok=Q->EE U i0 i1 q1 q2 Q (!l1) k (AR (I U i0) (I U i1) c1 k l1 d 0 Q):=by{let j:=EE U i0 i1 q1 q2 Q (!l1) k;unfold AR;extract_lets _ fin;(have i {d1 l:ℕ} {v1' nl1 o' v0':L} (htw:l=0\/l=1) (h:VO U i0 i1 d1 K Q nl1 (if l=1 then T q2 else Uj) o' v0' v1'):(fin d1 l v1' nl1).ok=Q->j (fin d1 l v1' nl1):=by{dsimp only[fin];refine Eg (P:=j) (λA _=>by rw[Vp.mp A]at h;exact Bf (twQ:=0) (by simpa using HU h) (by omega)) λA=>?_;have:nl1=l1:=by{grind [cases Bool]};subst nl1;cases l1<;>simp only[UX,UW,UV,↓reduceIte] <;> exact BT (λr=>Bf (twQ:=0) (by simpa[A9]using C.s1 r (HU h)) (by omega)) <| BT (λr=>Bf (twQ:=0) (by simpa[A9]using C.s1 r (HU h)) (by omega)) Uk});have r (nl:L) (h:F (I U i1) (if l1 then 3 else 2) (if nl then 1 else 0)=Q):=i (Uf rfl) (by simpa using JJ C.hne (nl1:=nl) s (by grind [cases Bool,F,A9,AA]));refine Dr (P:=j) (r K) <| Dr (r true) <| Dr (λh=>i (Uf rfl) (by simpa[A9]using C.s0 h s)) <| KJ (P:=j) (f:=λd' l=>fin (d+d') l K l1) λm G O y=>?_;have:=Vp.mp y;subst m;obtain⟨a,b,R⟩:=C.hq_10 (by omega);(refine i (o':=K) (v0':=Q) (by split_ifs<;>simp) ?_);obtain⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,z,h⟩|⟨rfl,z,h,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩:=R;all_goals first| (simpa using Ga a b s h) | exact z.elim (λx=>by simpa using J1 a b s x h) (λx=>by simpa using IM a b s x h) | omega}
lemma c4a_PCtx.mG7(j:VO U i0 i1 d K K a1 Uj o v0 v1)(i:U i0 Ui (ns,Q))(r:7<=k)(m:d+(if k<=8 then 2 else 3)=d':=by split_ifs<;>omega):EE U i0 i1 q1 q2 Q a1 k ⟨d',ns,0,if k==8||k==10 then 1 else 0,!ns,Q⟩:=by{obtain⟨a,b,l⟩:=C.hq_10 (by omega);(have hs':VO U i0 i1 d' ns Q a1 (if(if k==8||k==10 then 1 else 0)=1 then T q2 else Uj) K (!ns) Q:=by{subst m;obtain⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨rfl,x⟩|⟨rfl,x⟩|⟨rfl,x,y⟩|⟨rfl,x,y,_⟩:=l;all_goals first|omega|(simpa using BM (DB C.hne (Ga a b j x) i))|(simpa using BM (DB C.hne (IM a b j x y) i))});exact Bf (twQ:=0) hs' (by split_ifs<;>simp) rfl (by cases ns<;>simp) (by cases ns<;>simp)}
lemma c4a_PCtx.m56(A:VO U i0 i1 d Q K (!a1) Uj Q Q Q)(y:U i0 Ui Aa)
 (O:F (I U i0) 2 0=Q\/F (I U i0) 3 0=Q) (r:U i1 (K,!a1) (K,a1))
 (ak:(k==5||k==6)=Q) :
 EE U i0 i1 q1 q2 Q a1 k ⟨d+1+(if F (I U i0) 2 0 then 1 else 2)+3,Q,0,0,k==5,Q⟩:=by
 obtain⟨V,S,hw⟩:=C.hq_10 (by grind);let nl:=!(k==5);let i:=d+1+if F (I U i0) 2 0 then 1 else 2
 have⟨h1,x,ac⟩:U q2 Ui Aa/\U q2 Ac (Q,nl)/\¬U q2 Ab Ac:=by
  rcases(by grind:k=5\/k=6)with rfl|rfl<;>grind [Am]
 have h3:VO U i0 i1 i K K (!a1) (T q2) K Q Q:=by
  have z:VO U i0 i1 (d+1) Q K (!a1) (T q2) K K Q:=by simpa using Ga V S A h1
  by_cases l:F (I U i0) 2 0=Q
  . simpa[i,l,A9]using C.s0 l z
  . simpa[i,l,A9]using C.s0 (O.resolve_left l) (DB C.hne z y)
 obtain⟨lu,tr,ht,hl,h0,h1',hn,hq,_,R,_⟩:=(JJ C.hne h3 r).build;have s:=(hq q2 rfl).2.2
 let g:=update lu q2 nl;let m:VH n:=⟨q2,K,Q,Q,nl⟩
 refine⟨if nl then T q2 else Uj,by
  simpa[nl]using DB C.hne (⟨⟨g,tr++[m],Aj ht ⟨rfl,s,x,rfl⟩,
   by simp[hl],by simp[g,V.symm,h0],by simp[g,S.symm,h1'],
   λj a b c=>by grind [cases Bool,Function.update_apply],λq' h=>by grind [cases Bool,Function.update_apply],by simp,
   λhv G X Y=>by
    have aa:nl=K:=by grind [cases Bool]
    rcases R rfl G X λj hj=>by obtain⟨_,_,_,_⟩:=Y j hj;grind [cases Bool,Function.update_apply]with⟨t',ht',hl'⟩
    exact⟨t'++[m],Aj ht' (Cn ⟨rfl,s,x,rfl⟩ λ_ hm z=>by obtain rfl:=List.mem_singleton.mp hm;obtain⟨_,_,_,_⟩:=Y q2 z;have:=Ee (X q2);grind [Function.update_apply]),by simp[hl'];omega⟩,
   by simp⟩⟩:VO U i0 i1 (i+2) Q K a1 (if nl then T q2 else Uj) K (!nl) K) y,by grind⟩
lemma c4a_PCtx.r10{A r:L} :
 (Cp (I U i0) c0 (I U i1) c1 w k h03 A r).ok=Q ->
  EE U i0 i1 q1 q2 Q K k (Cp (I U i0) c0 (I U i1) c1 w k h03 A r):=by
 let i:=Hq U i0 i1;dsimp only[Cp];refine BR λ_=>?_
 repeat first
  | refine G0 (λ_ a b=>Bf (C.s0 b (C.s0 a i))) ?_
  | refine CA (λ_ a=>Bf (C.s0 a i)) ?_
  | refine BT (Bf <| C.s0 · i) ?_
 refine BR λG=>?_;set q:=A6 (I U i0) (I U i1) c0 w with m
 have S:=C.rq0 m G;refine BR λx=>?_
 refine Kn (by rw[Bool.not_eq_false']at x;exact x) Hp λX aa O R=>?_
 have j:=DB C.hne S R
 refine Eg (λh _=>E6 (m▸HH _ _ _ _) (by simpa[show q.l1=K by grind [cases Bool]]using j) rfl (by grind [cases Bool]) (by simp)) λad=>?_
 have s:q.l1=Q:=by grind [cases Bool]
 have y:=J2 (m▸s);rw[<-m]at y
 rw[s,y.1,y.2.1]at j;cases X<;>dsimp only[Bo] <;>
  simp only[y.1,y.2.1,UX,UW,UV,Bool.true_or,↓reduceIte]at j ⊢
 . have z:=aa rfl;have hp:=C.fp j
   repeat first|refine BT (Bf <| C.s1 · j) ?_|refine BT (Bf <| C.s1 · hp) ?_
   exact BT (C.m03 i · (AA.mp z)) <| JI (λY=>BR λ_ _=>C.mG7 i (AA.mp z) Y) Uk
 . have l:=O rfl
   repeat first
    | refine BT (Bf <| C.s1 · j) ?_
    | refine CA (λa b=>Bf (C.s0 l (C.s1 b (C.s1 a i)))) ?_
    | refine G0 (λa b c=>Bf (C.s0 l (C.s1 c (C.s0 b (C.s1 a i))))) ?_
    | refine G0 (λa b c=>Bf (C.s0 l (C.s1 c (C.s0 b (C.s0 l (C.s1 a i)))))) ?_
   exact BT (C.m03 i · (AA.mp l)) <|
    Dr (λV=>BR λ_ _=>C.m56 (a1:=K) (by
     split_ifs with h3;exact BM (C.s1 h3 i)
     obtain h'|⟨a,b⟩:=y.2.2;exact Vx h' h3;exact BM (C.s1 b (C.s1 a i)))
     (AA.mp l) (by grind [cases Bool]) (AA.mp (by grind [cases Bool,F,A9])) V) <|
    JI (λY=>BR λ_ _=>C.mG7 i (AA.mp l) Y) <| C.mA10 j
lemma c4a_PCtx.r11{R z:L}(Y:VJ n U Q)(ht:Y.tid=i1)(ha:Y.kind.activeBit=T Q)(hc:Y.kind.cost=c1) :
 (Cq (I U i0) c0 (I U i1) c1 w k h03 R z).ok=Q ->
  EE U i0 i1 q1 q2 Q Q k (Cq (I U i0) c0 (I U i1) c1 w k h03 R z):=by
 let i:=Hq U i0 i1;dsimp only[Cq];refine BR λ_=>BR λaf=>?_
 repeat first
  | refine KV (λ_ a _ b c=>Bf (C.s1 c (C.s1 b (C.s0 a i)))) ?_
  | refine KV (λ_ _ a b c=>Bf (C.s0 c (C.s0 b (C.s1 a i)))) ?_
  | refine If (λ_ a _ b=>Bf (C.s1 b (C.s0 a i))) ?_
  | refine If (λ_ _ a b=>Bf (C.s0 b (C.s1 a i))) ?_
  | refine CA (λa b=>Bf (C.s1 b (C.s0 a i))) ?_
  | refine CA (λa b=>Bf (C.s0 b (C.s1 a i))) ?_
  | refine CA (λa b=>Bf (C.s0 a (C.s1 b i))) ?_
 refine Dr (λag=>by
  have V:=C.fp (C.s0 ag i)
  repeat first|refine CA (λ_ b=>Bf (C.s1 b V)) ?_ | refine BT (Bf <| C.s1 · V) ?_
  exact Uk) <|
  Dr (λh03=>BT (λS=>Bf (C.s0 h03 (by simpa[hc,A9]using JK (C.s1 S i) ha (Ae ⟨ht,rfl⟩)))) Uk) ?_
 dsimp only[BW];set q:=A6 (I U i0) (I U i1) c0 w with r
 have l:=r▸HH (I U i0) (I U i1) c0 w
 refine Eg (λs=>BR λG=>?_) (λs=>BR λG=>?_)
 . have m:=KW C.hne C.hq_qs (C.s1 (Ie s) i) c0 (by grind) (by rw[<-r];grind [cases Bool])
   rw[<-r]at m;simp only[A9,↓reduceIte,U0]at m
   repeat first|refine CA (λ_ b=>E6 l (C.s0 b m)) ?_ | refine BT (E6 l <| C.s0 · m) ?_
   exact Uk
 . have m:=C.rq0 r G
   refine If (λap _ a b=>by rw[show q.l1=K by grind [cases Bool]]at m;exact E6 l (C.s0 a (C.s1 b m))) <| BR λA=>?_
   refine Kn (by rw[Bool.not_eq_false']at A;exact A) Hp λae _ aa ac=>?_
   have j:=DB C.hne m ac
   refine Eg (λh _=>E6 l (by simpa[h]using j) rfl (by grind [cases Bool]) (by simp)) λO=>?_
   rw[O]at j;cases ae<;>dsimp only[Bz]<;>simp only[UX,UW,UV,↓reduceIte]at j ⊢
   . have V:=C.fp j
     repeat first|refine BT (E6 l <| C.s1 · j) ?_|refine BT (E6 l <| C.s1 · V) ?_
     exact Uk
   . have y:=aa rfl
     refine Eg (λh _=>E6 l (C.s1 h j)) λai=>Eg (λh _=>E6 l (C.s1 h j)) λak =>
      CA (λa b=>Bf (C.s0 y (C.s1 b (C.s1 a i)))) <| CA (λa b=>C.m03 (C.s1 b i) a (AA.mp y)) ?_
     have X:=J3 (r▸by grind [cases Bool]) (r▸O) (by grind [cases Bool]) s;rw[<-r]at X
     refine Dr (λah=>BR λ_ _=>by
      have x:F (I U i1) 0 1=Q:=by grind [cases Bool]
      exact C.m56 (a1:=Q) (by
       split_ifs with h2;exact BM (C.s1 h2 i)
       obtain ad|h2'|⟨_,ab⟩:=X.2.2;simp[x,ad]at s;exact Vx h2' h2;exact BM (C.s1 ab (C.s1 x i)))
       (AA.mp y) (by grind [cases Bool]) (AA.mp x) ah) <|
      JI (λhg=>BR λ_ _=>C.mG7 (C.s1 (u:=0) (v:=1) (by grind [cases Bool]) i) (AA.mp y) hg) ?_
     rw[X.1]at j ⊢;rw[X.2.1]at j;exact C.mA10 (BM j)
end c4a_P
end c4a_S3
lemma B9{n:ℕ}{b:Z n}{k e:Fin n}(g:k≠e){a:L}{c j:ℕ}{f:Fin n}(l:j≠0->f≠k/\f≠e/\Av b f j)(o:(BI (I b k) a c j (I b e)).ok=Q):let s:=BI (I b k) a c j (I b e);VO b k e s.d s.sh a s.ol (if s.twQs=1 then T f else Uj) K K K:=by{change Gb b k e f a (BI (I b k) a c j (I b e));let i:=Hq b k e;cases a;exact BM i;revert o;dsimp only[BI];simp only[UW,UV,↓reduceIte];refine BT (BM <| CX g · i) <| BT (BM <| CX g · i) <| BR λr=>?_;have q:b k Ui (!F (I b k) 2 1,Q):=by{grind [cases Bool,F,A9,AA]};refine BT (λh=>BM (DB g (CX g h i) q)) <| BR λv _=>?_;have⟨m,t⟩:=E7 g i l c (by grind [cases Bool]);dsimp only[Gb]at m;rw[t]at m;exact BM (DB g m q)}
lemma Eh{n:ℕ}{f:Z n}{m i:Fin n}(e:m≠i){a:L}{c l:ℕ}{j:Fin n}(k:l≠0->j≠m/\j≠i/\Av f j l)(q:(BF (I f m) a c l (I f i)).ok=Q):let s:=BF (I f m) a c l (I f i);VO f m i s.d s.sh a s.ol (if s.twQs=1 then T j else Uj) K K K:=by{change Gb f m i j a (BF (I f m) a c l (I f i));let g:=Hq f m i;revert q;dsimp only[BF];(cases a<;>simp only[U0,U3,UX,UW,Bool.true_or,U1,UV,↓reduceIte]);{exact BT (BM <| CX e · g) <| CA (λa b=>BM (CX e b (CX e a g))) λh=>(E7 e g k c h).1};{refine BT (BM <| CX e · g) <| CA (λa b=>BM (CX e b (CX e a g))) <| Dr (λh ok=>(E7 e (CX e h g) k c ok).1) <| BR λr=>?_;have h23':F (I f m) 2 3=Q:=by{grind [cases Bool]};refine BT (BM <| CX e h23' <| CX e · g) <| BR λv _=>?_;have⟨o,t⟩:=E7 e g k c (by grind [cases Bool]);dsimp only[Gb]at o;rw[t]at o;exact BM (CX e h23' o)}}
lemma Gc{n:ℕ}{e:Z n}{i0 i1:Fin n}(m:i0≠i1)
 {A x:L} {G R w h:ℕ} {c j g:L}
 {k f:Fin n}
 (O:VJ n e K) (i:O.tid=i0) (l:O.kind.activeBit=T A) (o:O.kind.cost=G)
 (P:VJ n e Q) (r:P.tid=i1) (z:P.kind.activeBit=T x) (y:P.kind.cost=R)
 (s:w≠0->k≠i0/\k≠i1/\Av e k w)
 (v:h≠0->f≠i0/\f≠i1/\Am e f h)
 (t:c=Q->f≠i0/\f≠i1/\e f Ab Aa)
 (S:(AI (I e i0) A G (I e i1) x R w h c j g).ok=Q) :
 let p:=AI (I e i0) A G (I e i1) x R w h c j g
 ∃qOpt:Ug (Fin n),
  VO e i0 i1 p.d p.sh A x qOpt K
   (if p.sh then p.freeOpp else Q) (if p.sh then Q else p.freeOpp) /\
  ((p.twQs=1/\qOpt=T k) \/
   (p.tw10=1/\qOpt=T f) \/
   (p.twQs=0/\p.tw10=0/\(qOpt=Uj\/(qOpt=T f/\h=6)))):=by
 change EE e i0 i1 k f A x h (AI (I e i0) A G (I e i1) x R w h c j g)
 let q:=Hq e i0 i1;cases A<;>cases x<;>revert S<;>dsimp only[AI]
 . exact λ_=>Bf q
 . have U:VO e i0 i1 (0+G) Q K K Uj Q Q Q:=by simpa[o]using JK q l (Uf ⟨i,rfl⟩)
   refine BR λ_=>?_
   repeat first
    | refine G0 (λ_ a b=>Bf (DG m b (DG m a q))) ?_
    | refine CA (λ_ a=>Bf (DG m a q)) ?_
    | refine BT (Bf <| DG m · q) ?_
    | refine BT (Bf <| DG m · U) ?_
   exact Uk
 . exact c4a_PCtx.r10 ⟨m,O,i,l,o,s,v,t⟩
 . exact c4a_PCtx.r11 ⟨m,O,i,l,o,s,v,t⟩ P r z y
lemma G2{n:ℕ}{k:Z n}{t:Uh n}{A y:Fin n}
 {d:ℕ} {e w s:L} {l:Ug (Fin n)} {o1 v0 Y:L}
 (h:VO (Az t (Aq k)) A y d e w s l o1 v0 Y) :
 ∃(x:Ua n) (o:VI n),
  H k (xor t.1 e,x) o t/\o.length=d /\
  x A=xor (t.2 A) w/\x y=xor (t.2 y) s /\
  (∀j,j≠A->j≠y->T j≠l->x j=t.2 j) /\
  (∀q,l=T q->q≠A/\q≠y/\x q=!t.2 q) /\
  ((if e then v0 else Y)=Q->∀(S:Ub n) (r:Ua n),
   (∀j∈S,j≠A/\j≠y/\r j≠x j/\k j (!(xor t.1 e),r j) (!(xor t.1 e),x j)) ->
   ∃tr',H k (xor t.1 e,Ad S r x) tr' t/\tr'.length=d+S.card):=by
 obtain⟨z,O,V,hl,h0,h1,hn,hq,_,X,R⟩:=h.build;let m:=Az t (Aq k)
 have G {f O} (ht:H m (K,D) O (e,f)) :
  ∃t',H k (xor t.1 e,λj=>xor (t.2 j) (f j)) t' t/\t'.length=O.length:=by
  have hx:=C0 t ht
  rw[show Az t m=Aq k by funext i u v;have:=Ee (t.2 i);grind [cases Bool,Az],
   show A1 t (K,D)=t by ext j<;>simp[A1]]at hx
  exact⟨(O.map (A2 t)).reverse.map AX,Bk hx,by simp⟩
 obtain⟨o,U,P⟩:=G V
 refine⟨λj=>xor (t.2 j) (z j),o,U,P.trans hl,by simp[h0],by simp[h1],
  λj a b c=>by simp[hn j a b c],λq h=>by obtain⟨a,b,c⟩:=hq q h;exact⟨a,b,by simp[c]⟩,λhf S r hS=>?_⟩
 let g j:=xor (t.2 j) (r j)
 have hS' j hj:=show j≠A/\j≠y/\z j≠g j/\m j (!e,z j) (!e,g j)by
  obtain⟨_,_,_,_⟩:=hS j hj;have:=Jo (t.2 j) (r j) (z j) e;grind [cases Bool,Az,Aq]
 rcases(by cases e;exact R hf S g hS';exact X hf S g hS' :
  ∃t',H m (K,D) t' (e,Ad S g z)/\t'.length=d+S.card)with⟨t',ht',hl'⟩
 obtain⟨t'',ht'',hl''⟩:=G ht'
 rw[show(λj=>xor (t.2 j) (Ad S g z j))=Ad S r (λj=>xor (t.2 j) (z j))by funext j;have:=Jn (t.2 j) (r j);grind [Ad]]at ht''
 exact⟨t'',ht'',hl''.trans hl'⟩
lemma C5{n:ℕ}{l G x v O:Ub n}{t r lus lvs R:Ua n}{k g q1s q3s:Ug (Fin n)}{wp1 ws1 wp3 ws3:ℕ}(o:x⊆l.filter (λi=>decide (t i≠r i)))(m:v⊆l.filter (λi=>decide (lus i≠lvs i)))(z:G⊆l)(y:O⊆l)(aj:∀j∈l,T j≠k->t j=K)(ad:∀j∈l,T j≠g->r j=R j)(ag:∀q,k=T q->t q=Q)(ab:∀q,g=T q->r q=!R q)(ac:∀j∈l,T j≠q1s->lus j=K)(ah:∀j∈l,T j≠q3s->lvs j=R j)(X:∀q,q1s=T q->lus q=Q)(ak:∀q,q3s=T q->lvs q=!R q)(U:∀j∈l,t j=lus j->r j=lvs j->(j∈G↔j∈v))(V:∀j∈l,t j=lus j->r j=lvs j->(j∈x↔j∈O))(ai:k≠q1s->wp1=0->∀q,k=T q->q∉x/\q∉v)(Y:k≠q1s->ws1=0->∀q,q1s=T q->q∉x/\q∉v)(af:g≠q3s->wp3=0->∀q,g=T q->q∉x/\q∉v)(aa:g≠q3s->ws3=0->∀q,q3s=T q->q∉x/\q∉v):(x.card:ℤ)-(G.card:ℤ)<=(O.card:ℤ)-(v.card:ℤ)+(if k=q1s then 0 else(wp1:ℤ)+(ws1:ℤ))+(if g=q3s then 0 else(wp3:ℤ)+(ws3:ℤ)):=open Finset in by{classical let A:Ub n:=if k=q1s then ∅ else k.toFinset∪q1s.toFinset;let B:Ub n:=if g=q3s then ∅ else g.toFinset∪q3s.toFinset;let c:=A∪B;(have hu {j} (h:j∈l):j∉A↔t j=lus j:=by{by_cases e:T j=k<;>by_cases e':T j=q1s<;>grind [Option.mem_toFinset,Option.mem_def]});(have hv {j} (h:j∈l):j∉B↔r j=lvs j:=by{by_cases e:T j=g<;>by_cases e':T j=q3s<;>grind [cases Bool,Option.mem_toFinset,Option.mem_def]});have hY:x \ c=O \ c:=by{ext j;have:=@o j;have:=@y j;grind};have hX:G \ c=v \ c:=by{ext j;have:=@z j;have:=@m j;grind};let f (a b:Ug (Fin n)) (w:ℕ) (j:Fin n):ℕ := if a≠b/\j∈a.toFinset/\w≠0 then 1 else 0;have hs:=sum_le_sum (s:=c) λj hj=>show(if j∈x then 1 else 0)+(if j∈v then 1 else 0)<=f k q1s wp1 j+f q1s k ws1 j+f g q3s wp3 j+f q3s g ws3 j by{have:=@o j;have:=@m j;grind (splits:=15) [cases Bool,Option.mem_toFinset,Option.mem_def]};have cs S:∑j∈c,(if j∈S then 1 else 0)=(S∩c).card:=by{rw[<-card_filter,filter_mem_eq_inter,inter_comm]};(have P a b w:∑j∈c,f a b w j<=if a=b then 0 else w:=by{(dsimp only[f];by_cases h:a=b\/w=0;{obtain rfl|rfl:=h<;>simp});have h1:∑j∈c,(if a≠b/\j∈a.toFinset/\w≠0 then 1 else 0)=(a.toFinset∩c).card:=by{rw[<-cs];congr 1;ext j;grind};have h2:=UG (inter_subset_left (s₁ := a.toFinset) (s₂ := c));rw[h1];cases a<;>simp_all;omega});have:=P k q1s wp1;have:=P q1s k ws1;have:=P g q3s wp3;have:=P q3s g ws3;have:=UC x c;have:=UC G c;have:=UC O c;have:=UC v c;simp only[sum_add_distrib,cs]at hs;grind}
lemma Fq{n:ℕ}{c h l z m:Ub n}{w y r:Ua n}{a b:Ug (Fin n)}{R P:ℕ}(k:h⊆c.filter (λi=>decide (K≠r i)))(g:m⊆c.filter (λi=>decide (w i≠y i)))(A:∀j∈c,T j≠a->w j=K)(t:∀j∈c,T j≠b->y j=r j)(G:∀q,a=T q->w q=Q)(O:∀q,b=T q->y q=!r q)(s:∀j∈c,T j≠a->T j≠b->(j∈z↔j∈h))(v:∀j∈c,T j≠a->T j≠b->(j∈m↔j∈l))(o:z⊆c)(x:l⊆c)(e:R=0->∀q,a=T q->q∉m/\q∉h)(f:P=0->∀q,b=T q->q∉m/\q∉h):(m.card:ℤ)-(z.card:ℤ)<=(l.card:ℤ)-(h.card:ℤ)+(R:ℤ)+(P:ℤ):=by{have:=C5 (lus:=D) (lvs:=r) (q1s:=Uj) (q3s:=Uj) (ws1:=0) (ws3:=0) g k o x A t G O (by grind) (by grind) (by grind) (by grind) (λj S _ _=>by grind [cases Bool]) (λj S _ _=>by grind [cases Bool]) (λ_=>e) (by grind) (λ_=>f) (by grind);grind}
def Ar{n:ℕ}(a:Z n)(j:Fin n)(c b:L):Prop:=c≠b/\a j (K,c) (Q,b)/\¬a j (K,c) (K,b)/\¬a j (Q,c) (Q,b)
def Ay{n:ℕ}(a:Z n)(j:Fin n)(c b:L):Prop:=c≠b/\a j (Q,c) (K,b)/\¬a j (K,c) (K,b)/\¬a j (Q,c) (Q,b)
lemma FI{n:ℕ}{a:Z n}{q:Fin n}(h:Am a q 6):∀l1 l2,¬Ar a q l1 l2/\¬Ay a q l1 l2:=by{grind [cases Bool,Am,Ar,Ay]}
lemma FJ{n:ℕ}{a:Z n}{t:Uh n}{q:Fin n}(h:Am (Az t (Aq a)) q 6):∀l1 l2,¬Ar a q l1 l2/\¬Ay a q l1 l2:=by{have:=Ee (t.2 q);grind [cases Bool,Am,Ar,Ay,Az,Aq]}
lemma Dl{n:ℕ}{a:Z n}{q:Fin n}(c:a q Ab Ac)(b:¬a q Ac Ui):∀l2 l2',¬Ar a q Q l2/\¬Ay a q K l2':=by{grind [cases Bool,Ar,Ay]}
lemma CG{n:ℕ}{a:Z n}{t:Uh n}{q:Fin n}(c:Az t (Aq a) q Ab Ac)(b:¬Az t (Aq a) q Ac Ui):∀l1 l1',(t.1=K->¬Ay a q l1 (!t.2 q)/\¬Ar a q l1' (t.2 q))/\(t.1=Q->¬Ar a q l1 (!t.2 q)/\¬Ay a q l1' (t.2 q)):=by{grind [cases Bool,Ar,Ay,Az,Aq]}
lemma Ig{n:ℕ}{a:Z n}{q:Fin n}(c:a q Ab Ac\/a q Ui Aa)(b:¬a q Aa Ab):∀l2 l2',¬Ay a q Q l2/\¬Ar a q K l2':=by{grind [cases Bool,Ar,Ay]}
lemma Ih{n:ℕ}{a:Z n}{t:Uh n}{q:Fin n}(c:Az t (Aq a) q Ab Ac\/Az t (Aq a) q Ui Aa)(b:¬Az t (Aq a) q Aa Ab):∀l1 l1',(t.1=Q->¬Ay a q l1 (!t.2 q)/\¬Ar a q l1' (t.2 q))/\(t.1=K->¬Ar a q l1 (!t.2 q)/\¬Ay a q l1' (t.2 q)):=by{grind [cases Bool,Ar,Ay,Az,Aq]}
lemma HA{n:ℕ}{a:Z n}{q:Fin n}(c:a q Ui Ac)(b:¬a q Ab Aa)(e:¬Af (a q) Q):∀l2 l2',¬Ay a q Q l2/\¬Ar a q K l2':=by{grind [cases Bool,Ar,Ay,Af]}
lemma HB{n:ℕ}{a:Z n}{t:Uh n}{q:Fin n}(e:Az t (Aq a) q Ui Ac)(c:¬Az t (Aq a) q Ab Aa)(b:∀d,¬Af (a q) d):∀l1 l1',(t.1=Q->¬Ay a q l1 (!t.2 q)/\¬Ar a q l1' (t.2 q))/\(t.1=K->¬Ar a q l1 (!t.2 q)/\¬Ay a q l1' (t.2 q)):=by{have:=b K;have:=b Q;grind [cases Bool,Ar,Ay,Af,Az,Aq]}
lemma Ii{n:ℕ}{a:Z n}{t:Uh n}{q:Fin n}(e:t.1=Q)(c:Az t (Aq a) q Ab Aa)(b:¬a q Ab Aa):t.2 q=K/\a q Ac Ui/\∀l1,¬Ar a q l1 Q:=by{have:=Ee (t.2 q);grind [cases Bool,Ar,Az,Aq]}
lemma HV{n:ℕ}{a O:Ub n}{e b:Ua n}(f:O=a.filter (λi=>decide (e i≠b i)))(c:∀j∉a,e j=b j):Ad O b e=b:=by{funext j;grind [Ad]}
lemma DX{c m e f a:ℕ}{b:ℤ}(g:(m:ℤ)<=b)(h:(c:ℤ)*b+e+f<=a):c*m+e+f<=a:=by{have:=mul_le_mul_of_nonneg_left g (Nat.cast_nonneg c);exact_mod_cast (show(c:ℤ)*m+e+f<=a by omega)}
structure c4a_Part4 {n : ℕ} (U : Z n) (W : Ue (Fin n)) (lu lv : Fin n → L) (S0 S1 A B : Ue (Fin n)) : Prop where
 a:Disjoint S0 S1
 b:Disjoint S0 A
 c:Disjoint S0 B
 d:Disjoint S1 A
 e:Disjoint S1 B
 f:Disjoint A B
 hO:S0∪S1∪A∪B=W.filter (λi=>decide (lu i≠lv i))
 e0:∀i∈S0,U i (false,lu i) (false,lv i)
 e1:∀i∈S1,U i (true,lu i) (true,lv i)
 eA:∀i∈A,U i (false,lu i) (true,lv i)
 eB:∀i∈B,U i (true,lu i) (false,lv i)
section c4a_P4
variable {n : ℕ} {U : Z n} {W S0 S1 A B A0 B0 AB X : Ue (Fin n)} {lu lv : Fin n → L}
lemma c4a_Part4.cle(p:c4a_Part4 U W lu lv S0 S1 A B):(S0∪S1∪A∪B).card<=W.card:=p.hO▸UF _ _
lemma c4a_Part4.hov(p:c4a_Part4 U W lu lv S0 S1 A B)(a:∀j∉W,lu j=lv j):Ad (S0∪S1∪A∪B) lv lu=lv:=HV p.hO a
lemma c4a_Part4.mk5(a:VK U W lu lv)(c:X⊆a.AB) :
 c4a_Part4 U W lu lv a.S0 a.S1 (a.A0∪X) (a.B0∪(a.AB \ X)):=by
 refine⟨a.d01,?_,?_,?_,?_,?_,?_,a.eS0,a.eS1,?_,?_⟩
 all_goals first
  | (rw[UB];have:=a.d0A;have:=a.d0B;have:=a.d0AB;have:=a.d1A;have:=a.d1B;have:=a.d1AB;have:=a.dAB0;have:=a.dAAB;have:=a.dBAB;grind [Finset.disjoint_left])
  | (rw[<-a.hOeq];ext j;grind)
  | (intro i b;have:=a.eA0 i;have:=a.eB0 i;have:=a.eAB i;grind)
lemma c4a_Part4.swap(p:c4a_Part4 U W lu lv S0 S1 A B):c4a_Part4 (AG U) W lu lv S1 S0 B A :=
 ⟨p.a.symm,p.e,p.d,p.c,p.b,p.f.symm,by rw[<-p.hO];ext j;grind,
  λi g=>by simpa[AG]using p.e1 i g,λi g=>by simpa[AG]using p.e0 i g,
  λi g=>by simpa[AG]using p.eB i g,λi g=>by simpa[AG]using p.eA i g⟩
lemma c4a_Part4.run1(p:c4a_Part4 U W lu lv S0 S1 A B)(h:VJ n U K)(l m:L)(t:h.tid∉W)(k:A.card+1<=B.card)(r:h.ready lu)(o:h.kind.isAlt=K)(g:∀j∉W,lu j=lv j):∃i,i.length=(S0∪S1∪A∪B).card+h.kind.cost*(B.card-A.card+m.toNat-l.toNat)/\H U (l,lu) i (m,lv):=by{obtain⟨i,s,q⟩:=DL h S0 S1 A B l m lv lu p.a p.b p.c p.d p.e p.f (by rw[p.hO];grind) k r p.e0 p.e1 p.eA p.eB;rw[h.afterFires_of_not_alt o,p.hov g]at q;exact⟨i,s,q⟩}
lemma c4a_Part4.runEq(p:c4a_Part4 U W lu lv S0 S1 A B)(l:L)(k:A.card=B.card)(h:1<=A.card)(g:∀j∉W,lu j=lv j):∃i,i.length<=(S0∪S1∪A∪B).card/\H U (l,lu) i (l,lv):=by{let w:c3a_WP U W lu lv:=⟨S0,S1,A,B,p.a,p.b,p.c,p.d,p.e,p.f,p.hO,p.e0,p.e1,p.eA,p.eB⟩;obtain⟨i,o,m⟩:=w.ebw l (.inl h) k;rw[p.hov g]at m;exact⟨i,o,m⟩}
end c4a_P4
lemma HW{n:ℕ}(hn:5<=n){P:Z n}{s0 t:Uh n}{G:VI n}(Y:An P s0 t G)(aN:s0.1=K)(aZ:s0.2=D){i0 i1:Fin n}(bf:i0≠i1){a0 a1:L}{R U:ℕ}{p0:VJ n (J G) K}{p1:VJ n (J G) Q}(aA:p0.tid=i0)(a2:p0.kind.activeBit=T a0)(ai:p0.kind.isAlt=K)(aF:p0.kind.cost=R)(a3:1<=R)(aY:p1.tid=i1)(aU:p1.kind.activeBit=T a1)(ae:p1.kind.isAlt=K)(aB:p1.kind.cost=U)(a6:1<=U){l q:L}{s v:Ua n}{aR aV:VI n}{d1 d3:ℕ}{V O:L}(az:H (J G) (K,D) aR (l,s))(ah:aR.length=d1)(aS:s i0=a0)(a4:s i1=a1)(aD:H (J G) (q,v) aV t)(ad:aV.length=d3)(bn:v i0=a0)(bp:v i1=a1)(au:V=Q->∀S:Ub n,(∀j∈S,j≠i0/\j≠i1/\s j≠v j/\J G j (!l,s j) (!l,v j))->∃tr1',H (J G) (K,D) tr1' (l,Ad S v s)/\tr1'.length=d1+S.card)(aw:O=Q->∀S:Ub n,(∀j∈S,j≠i0/\j≠i1/\s j≠v j/\J G j (!q,s j) (!q,v j))->∃tr3',H (J G) (q,Ad S s v) tr3' t/\tr3'.length=d3+S.card)(o:VK (J G) ((univ.erase i0).erase i1) s v){aJ aH:ℤ}(aW:(o.B0.card:ℤ)-((o.A0∪o.AB).card:ℤ)<=aJ)(aX:(o.A0.card:ℤ)-((o.B0∪o.AB).card:ℤ)<=aH)(y:(R:ℤ)*(aJ+q.toNat-l.toNat)+d1+d3<=12)(z:(U:ℤ)*(aH+l.toNat-q.toNat)+d1+d3<=12)(aC:d1+d3+min R U<=12)(X:l=q->V=K->O=K->d1+d3+R+U<=12):G.length<=3*n:=open Finset in by{classical let ag:=J G;have ba:s0=(K,D):=Vm aN aZ;let W2:=(univ.erase i0).erase i1;let aI:=W2.filter (λi=>decide (s i≠v i));let a:=o.A0.card;let b:=o.B0.card;let x:=o.AB.card;(have bt:l.toNat<=1/\q.toNat<=1:=by{cases l<;>cases q<;>decide});have bs:W2.card=n-2:=by{rw[Uq (Um.mpr ⟨bf.symm,Uo _⟩),Uq (Uo _),Us,Vl];omega};have r:∀j∉W2,s j=v j:=by{grind};have a5:p0.ready s:=by{simp[PumpSpec.ready,a2,aA,aS]};have aP:p1.ready s:=by{simp[PumpSpec.ready,aU,aY,a4]};have cl ta (ht:H ag (K,D) ta t) (hl:ta.length<=3*n):G.length<=3*n := (Y.2 _ (by rw[ba];exact AT (Be Y.1) ht)).trans hl;have av t2 (ht:H ag (l,s) t2 (q,v)) (hl:t2.length+d1+d3<=3*n):G.length<=3*n := cl _ (Aj (Aj az ht) aD) (by simp[ah,ad];omega);have aq k (hk:k<=x):∃A B,c4a_Part4 ag W2 s v o.S0 o.S1 A B/\A.card=a+k/\B.card=b+(x-k):=by{obtain⟨aO,hX,a7⟩:=exists_subset_card_eq hk;exact⟨o.A0∪aO,o.B0∪(o.AB \ aO),c4a_Part4.mk5 o hX,by rw[UE (o.dAAB.mono_right hX),a7],by rw[UE (o.dBAB.mono_right UM),card_sdiff,inter_eq_left.mpr hX,a7]⟩};have ar k m (hbd:R*m+d1+d3<=12) (hk:k<=x:=by omega) (hBA:a+k+1<=b+(x-k):=by omega) (hm:b+(x-k)-(a+k)+q.toNat-l.toNat<=m:=by (try simp only[toNat_false,toNat_true]);omega):G.length<=3*n:=by{obtain⟨A,B,g,_,_⟩:=aq k hk;have:=g.cle;obtain⟨t2,hl,ht⟩:=g.run1 p0 l q (by simp[W2,aA]) (by omega) a5 ai r;have:=Nat.mul_le_mul_left R (by omega:B.card-A.card+q.toNat-l.toNat<=m);exact av t2 ht (by rw[hl,aF];omega)};have ay k m (hbd:U*m+d1+d3<=12) (hk:k<=x:=by omega) (hAB:b+(x-k)+1<=a+k:=by omega) (hm:a+k-(b+(x-k))+l.toNat-q.toNat<=m:=by (try simp only[toNat_false,toNat_true]);omega):G.length<=3*n:=by{obtain⟨A,B,g,_,_⟩:=aq k hk;have:=g.cle;obtain⟨t2,hl,ht⟩:=B1 p1 o.S0 o.S1 A B l q v s g.a g.b g.c g.d g.e g.f (by rw[g.hO];grind) (by omega) aP g.e0 g.e1 g.eA g.eB;rw[p1.afterFires_of_not_alt ae,g.hov r]at ht;have:=Nat.mul_le_mul_left U (by omega:A.card-B.card+l.toNat-q.toNat<=m);exact av t2 ht (by rw[hl,aB];omega)};(have aG k (hbd:(if l=K/\q=Q then R else if l=Q/\q=K then U else R+U)+d1+d3<=12) (hk:k<=x:=by omega) (heq:a+k=b+(x-k):=by omega):G.length<=3*n:=by{obtain⟨A,B,g,_,_⟩:=aq k hk;have:=g.cle;obtain⟨k0,k1,t2,_,_,bc,hl,ht⟩:=Er p0 p1 o.S0 o.S1 A B l q v s g.a g.b g.c g.d g.e g.f (by rw[g.hO];grind) (by rw[g.hO];grind) (by omega) a5 aP (by grind) g.e0 g.e1 g.eA g.eB;rw[p1.afterFires_of_not_alt ae,p0.afterFires_of_not_alt ai,g.hov r]at ht;refine av t2 ht ?_;rw[hl,aF,aB];(have:k0*R+k1*U<=if l=K/\q=Q then R else if l=Q/\q=K then U else R+U:=by{rcases(by omega:k0=0\/k0=1)with rfl|rfl<;>rcases(by omega:k1=0\/k1=1)with rfl|rfl<;>cases l<;>cases q<;>simp at bc ⊢});omega});have:=UE o.dAAB;have:=UE o.dBAB;by_cases bl:a+x+1<=b;exact ar x (b-a-x+q.toNat-l.toNat) (DX (by omega) y);by_cases bm:b+x+1<=a;exact ay 0 (a-b-x+l.toNat-q.toNat) (DX (by omega) z);by_cases bq:(a+b+x) % 2=0;({let k:=(b+x-a) / 2;by_cases w:l=q;({subst w;by_cases hp:1<=a+k;{obtain⟨_,_,g,_,_⟩:=aq k (by omega);have:=g.cle;obtain⟨t2,hl,ht⟩:=g.runEq l (by omega) (by omega) r;exact av t2 ht (by omega)};{have hO:o.S0∪o.S1=aI:=by{simpa[aI,W2,card_eq_zero.mp (by omega:a=0),card_eq_zero.mp (by omega:b=0),card_eq_zero.mp (by omega:x=0)]using o.hOeq};let Sa:=if l then o.S1 else o.S0;let So:=if l then o.S0 else o.S1;(have hd:Disjoint Sa So:=by{cases l<;>simp[Sa,So,o.d01,o.d01.symm]});(have hu:Sa∪So=o.S0∪o.S1:=by{cases l<;>simp[Sa,So,union_comm]});have hc:Sa.card+So.card<=n-2:=by{rw[<-UE hd,hu,hO];exact(UF _ _).trans (by omega)};(have aT j (hj:j∈Sa):ag j (l,s j) (l,v j):=by{cases l<;>simp only[Sa,↓reduceIte,UV]at hj;exact o.eS0 j hj;exact o.eS1 j hj});(have aQ j (hj:j∈So):j≠i0/\j≠i1/\s j≠v j/\ag j (!l,s j) (!l,v j):=by{(have:j∈aI:=hO▸hu▸UI Sa hj;cases l<;>simp only[So,↓reduceIte,UV,UX,UW]at hj ⊢);exact⟨by grind,by grind,by grind,o.eS1 j hj⟩;exact⟨by grind,by grind,by grind,o.eS0 j hj⟩});cases V;({(cases O;exact aG 0 (by have:=X rfl rfl rfl;split_ifs<;>omega));obtain⟨ts,aK,af⟩:=BG l Sa v s aT;rw[show Ad Sa v s=Ad So s v by funext j;have:=congrFun (HV hO r) j;grind [Ad,disjoint_left]]at af;obtain⟨t3',ht3',hl3'⟩:=aw rfl So aQ;exact cl _ (Aj (Aj az af) ht3') (by simp[ah,aK,hl3'];omega)});{obtain⟨t1',ht1',hl1'⟩:=au rfl So aQ;obtain⟨ts,aK,af⟩:=BG l Sa v (Ad So v s) (λj hj=>by rw[Ah (UB.mp hd hj)];exact aT j hj);rw[<-C6,union_comm,hu,HV hO r]at af;exact cl _ (Aj (Aj ht1' af) aD) (by simp[hl1',aK,ad];omega)}}});{(cases l<;>cases q;exact Vx rfl w);{by_cases hc:R<=U\/k=x;exact aG k (by obtain _|_:=hc;simp;omega;simpa using DX (m:=1) (b:=aJ+1-0) (by omega) (by simpa using y));exact ay (k+1) 1 (by push Not at hc;omega)};{by_cases hc:U<=R\/k=0;exact aG k (by obtain _|_:=hc;simp;omega;simpa using DX (m:=1) (b:=aH+1-0) (by omega) (by simpa using z));exact ar (k-1) 1 (by push Not at hc;omega)};exact Vx rfl w}});{let kA:=(b+x-a+1) / 2;let kB:=(b+x-a-1) / 2;by_cases w:l=q;subst w;by_cases h:R<=U;exact ar kB 1 (by omega);exact ay kA 1 (by omega);cases l<;>cases q;exact Vx rfl w;exact ay kA 0 (by omega);exact ar kB 0 (by omega);exact Vx rfl w}}
lemma G3{n:ℕ}{P f:Z n}{s0 t:Uh n}{tr:VI n}(hn:5<=n)(hs:An P s0 t tr)(U:∀i u v,f i u v->P i u v){c:Fin n}{am:L}{pm:VJ n f K}(ha:pm.kind.activeBit=T am)(au:pm.kind.isAlt=K){o q:L}{l k:Ua n}{R t3:VI n}(aw:H f s0 R (o,l))(X:l pm.tid=am)(az:H f (q,k) t3 t)(aE:k pm.tid=am){x S1 A B:Ub n}(p:c4a_Part4 f ((univ.erase pm.tid).erase c) l k x S1 A B){co r:ℤ}(ap:(l c=k c/\co=0)\/(l c≠k c/\(f c (K,l c) (K,k c)\/f c (Q,l c) (Q,k c))/\co=0)\/(l c≠k c/\f c (K,l c) (Q,k c)/\co=-1)\/(l c≠k c/\f c (Q,l c) (K,k c)/\co=1))(aK:(B.card:ℤ)-A.card<=r)(hg:(R.length:ℤ)+t3.length+pm.kind.cost*(r+co+q.toNat-o.toNat)<=11):tr.length<=3*n\/(B.card:ℤ)-A.card<=(if o=K/\q=Q then -1 else 0)-co:=open Finset in by{classical (let W1:=univ.erase pm.tid;have aU:o.toNat<=1/\q.toNat<=1:=by{cases o<;>cases q<;>decide});have wc:W1.card=n-1:=by{rw[Uq (Uo _),Us,Vl]};have mn:pm.tid∉W1:=λh=>(Um.mp h).1 rfl;have no:c∉x∪S1∪A∪B:=by{rw[p.hO];simp};have m:∀j∉W1,l j=k j:=by{grind};(have⟨O,Y,a,b,g,df⟩:∃O Y a b,c4a_Part4 f W1 l k O Y a b/\(b.card:ℤ)-a.card=B.card-A.card+co:=by{obtain⟨pD,pB,pC,pD',pE,pF,pO,p0,p1,pA,pB'⟩:=p;obtain⟨hq,rfl⟩|⟨hn',h0|h1,rfl⟩|⟨hn',G,rfl⟩|⟨hn',aM,rfl⟩:=ap;(on_goal 5=>refine⟨x,S1,A,insert c B,⟨pD,pB,?_,pD',?_,?_,?_,p0,p1,pA,by grind⟩,by rw[UD (by grind)];push_cast;omega⟩);(on_goal 4=>refine⟨x,S1,insert c A,B,⟨pD,?_,pC,?_,pE,?_,?_,p0,p1,by grind,pB'⟩,by rw[UD (by grind)];push_cast;omega⟩);(on_goal 3=>refine⟨x,insert c S1,A,B,⟨?_,pB,pC,?_,?_,pF,?_,p0,by grind,pA,pB'⟩,by omega⟩);(on_goal 2=>refine⟨insert c x,S1,A,B,⟨?_,?_,?_,pD',pE,pF,?_,by grind,p1,pA,pB'⟩,by omega⟩);(on_goal 1=>refine⟨x,S1,A,B,⟨pD,pB,pC,pD',pE,pF,?_,p0,p1,pA,pB'⟩,by omega⟩);all_goals first|(rw[UB];grind [disjoint_left])|(ext j;have:=congrFun (Vw Membership.mem pO) j;grind)});have S:(O∪Y∪a∪b).card<=n-1:=g.cle.trans (by omega);have cl t2 (h:H f (o,l) t2 (q,k)) (hl:t2.length+R.length+t3.length<=3*n):tr.length<=3*n:=by{have:=hs.2 _ (AT U (Aj (Aj aw h) az));simp at this;omega};by_cases ar:a.card+1<=b.card;{left;obtain⟨t2,hl,ay⟩:=g.run1 pm o q mn ar (by simp[PumpSpec.ready,ha,X]) au m;have:pm.kind.cost*(b.card-a.card+q.toNat-o.toNat)+R.length+t3.length<=11 := DX (b:=r+co+q.toNat-o.toNat) (by omega) (by omega);exact cl t2 ay (by rw[hl];omega)};by_cases V:b.card=a.card/\o=K/\q=Q;{left;obtain⟨as,rfl,rfl⟩:=V;simp only[toNat_false,toNat_true,Nat.cast_one,Nat.cast_zero]at hg;have aI:pm.kind.cost*1+R.length+t3.length<=11:=DX (b:=r+co+1-0) (by omega) (by omega);by_cases hp:1<=a.card;{obtain⟨te,aS,ax⟩:=g.runEq K as.symm hp m;obtain⟨tp,z,y,_⟩:=Fp pm ha (s:=(K,k)) rfl aE;exact cl (te++tp) (Aj ax y) (by simp only[U9,z];omega)};{have ho:=g.hO;have hov:=g.hov m;rw[Ut.mp (by omega:a.card=0),Ut.mp (by omega:b.card=0),union_empty,union_empty]at ho S hov;obtain⟨q0,aq,ab⟩:=BG K O k l g.e0;obtain⟨tp,z,y,_⟩:=Fp pm ha (s:=(K,Ad O k l)) rfl (by dsimp only;rw[Ah (λhi=>mn (Ul.mp (ho▸UH Y hi)).1)];exact X);obtain⟨q1,av,w⟩:=BG Q Y k (Ad O k l) (λi hi=>by rw[Ah (UA.mp g.a hi)];exact g.e1 i hi);rw[<-C6,hov]at w;rw[UE g.a]at S;exact cl (q0++tp++q1) (Aj (Aj ab y) w) (by simp[aq,z,av];omega)}};{right;split_ifs with G;have:b.card≠a.card:=λe=>V ⟨e,G.1,G.2⟩;omega;omega}}
lemma Ij{n:ℕ}(hn:5<=n){P:Z n}{U t:Uh n}{g:VI n}(e:An P U t g)(w:U.1=K)(z:U.2=D){x a:Fin n}(ag:x≠a){Y:L}{cP:ℕ}{V:VJ n (J g) K}(s:V.tid=x)(r:V.kind.activeBit=T Y)(j:V.kind.isAlt=K)(m:V.kind.cost=cP)(R:1<=cP){su sv:L}{c b:Ua n}{O S:VI n}{d1 d3:ℕ}(y:H (J g) (K,D) O (su,c))(o:O.length=d1)(i:c x=Y)(G:H (J g) (sv,b) S t)(q:S.length=d3)(h:b x=Y)(l:VK (J g) ((univ.erase x).erase a) c b){f A:ℤ}(ab:(c a=b a/\f=0)\/(c a≠b a/\(J g a (K,c a) (K,b a)\/J g a (Q,c a) (Q,b a))/\f=0)\/(c a≠b a/\J g a (K,c a) (Q,b a)/\f=-1)\/(c a≠b a/\J g a (Q,c a) (K,b a)/\f=1))(v:(l.B0.card:ℤ)-((l.A0∪l.AB).card:ℤ)<=A)(k:(d1:ℤ)+(d3:ℤ)+(cP:ℤ)*(A+f+(sv.toNat:ℤ)-(su.toNat:ℤ))<=11):g.length<=3*n\/(l.B0.card:ℤ)-((l.A0∪l.AB).card:ℤ)<=(if su=K/\sv=Q then -1 else 0)-f:=by{have X:U=(K,D):=Vm w z;subst s m o q;exact G3 hn e (Be e.1) r j (X.symm▸y) i G h (by simpa using c4a_Part4.mk5 l (Finset.Subset.refl l.AB)) ab v k}
lemma Ik{n:ℕ}(hn:5<=n){P:Z n}{Y t:Uh n}{g:VI n}(f:An P Y t g)(y:Y.1=K)(G:Y.2=D){z a:Fin n}(aj:z≠a){am:L}{cP:ℕ}{pm:VJ n (J g) Q}(x:pm.tid=z)(w:pm.kind.activeBit=T am)(l:pm.kind.isAlt=K)(q:pm.kind.cost=cP)(V:1<=cP){su sv:L}{c b:Ua n}{U X:VI n}{d1 d3:ℕ}(A:H (J g) (K,D) U (su,c))(r:U.length=d1)(k:c z=am)(S:H (J g) (sv,b) X t)(s:X.length=d3)(j:b z=am){W2:Ub n}(O:(univ.erase z).erase a=W2)(o:VK (J g) W2 c b){e R:ℤ}(ak:(c a=b a/\e=0)\/(c a≠b a/\(J g a (K,c a) (K,b a)\/J g a (Q,c a) (Q,b a))/\e=0)\/(c a≠b a/\J g a (K,c a) (Q,b a)/\e=1)\/(c a≠b a/\J g a (Q,c a) (K,b a)/\e=-1))(v:(o.A0.card:ℤ)-((o.B0∪o.AB).card:ℤ)<=R)(m:(d1:ℤ)+(d3:ℤ)+(cP:ℤ)*(R+e+(su.toNat:ℤ)-(sv.toNat:ℤ))<=11):g.length<=3*n\/(o.A0.card:ℤ)-((o.B0∪o.AB).card:ℤ)<=(if su=Q/\sv=K then -1 else 0)-e:=by{have ac:Y=(K,D):=Vm y G;subst x q O;(let pm':VJ n (AG (J g)) K:=⟨pm.tid,pm.kind,by cases hk:pm.kind<;>simpa[hk,AG,Ai,Af,AU,A3]using pm.valid⟩);(have h:=G3 hn (Ba f) (λi _ _ h=>Be f.1 i _ _ h) (pm:=pm') w l (BV (ac.symm▸A)) k (BV S) j (c4a_Part4.swap (by simpa using c4a_Part4.mk5 o (Finset.empty_subset o.AB))) (co:=e) (by grind [AG]) v (by cases su<;>cases sv<;>simpa[Bool.toNat,r,s]using m));simpa[List.length_map,Bool.not_eq_false',Bool.not_eq_true']using h}
inductive M3C | m0 | m1 | m2 | m3 | m4 | m5 | m6 | m7
def JL(a b:L):L:=bif a then b else !b
structure EW where
 p01:Nat
 p02:Nat
 p03:Nat
 p10:Nat
 p12:Nat
 p13:Nat
 p20:Nat
 p21:Nat
 p23:Nat
 p30:Nat
 p31:Nat
 p32:Nat
def MW(a:Nat):EW:=⟨a,Nat.mul a 2,Nat.mul a 4,Nat.mul a 8,Nat.mul a 16,Nat.mul a 32,Nat.mul a 64,Nat.mul a 128,Nat.mul a 256,Nat.mul a 512,Nat.mul a 1024,Nat.mul a 2048⟩
def KK(a b:L)(w:EW):EW :=
 match a,b with
 | false,false=>⟨w.p10,w.p20,w.p30,w.p01,w.p21,w.p31,w.p02,w.p12,w.p32,w.p03,w.p13,w.p23⟩
 | false,true =>⟨w.p01,w.p31,w.p21,w.p10,w.p30,w.p20,w.p13,w.p03,w.p23,w.p12,w.p02,w.p32⟩
 | true, false=>⟨w.p32,w.p02,w.p12,w.p23,w.p03,w.p13,w.p20,w.p30,w.p10,w.p21,w.p31,w.p01⟩
 | true, true =>⟨w.p23,w.p13,w.p03,w.p32,w.p12,w.p02,w.p31,w.p21,w.p01,w.p30,w.p20,w.p10⟩
def ew0:EW:=MW 1
def ew1:EW:=MW 4096
def MM:Nat:=16777216
def MN:Nat:=33554432
def JM:Nat:=67108864
structure Cfg where
 mode:M3C
 c0:Nat
 c1:Nat
 ts:L
 a0:L
 a1:L
 tl0:L
 tl1:L
 noW0:L
 noW1:L
 ew0r:EW
 ew1r:EW
def Bu(m:M3C)(h g:Nat)(f j i e a:L):Cfg :=
 let b:=match m with|.m2 | .m3 | .m4 | .m5 | .m7=>Q | _=>beq h 2
 let c:=match m with|.m1 | .m3 | .m4 | .m5 | .m6=>Q | _=>beq g 2
 ⟨m,h,g,f,j,i,e,a,b,c,KK f e ew0,KK f a ew1⟩
lemma Hr(m c0 c1 ts a0 a1 tl0 tl1):(Bu m c0 c1 ts a0 a1 tl0 tl1).c0=c0:=rfl
lemma Hs(m c0 c1 ts a0 a1 tl0 tl1):(Bu m c0 c1 ts a0 a1 tl0 tl1).c1=c1:=rfl
lemma Ew(m c0 c1 ts a0 a1 tl0 tl1):(Bu m c0 c1 ts a0 a1 tl0 tl1).ts=ts:=rfl
lemma IN(m c0 c1 ts a0 a1 tl0 tl1):(Bu m c0 c1 ts a0 a1 tl0 tl1).a0=a0:=rfl
lemma IP(m c0 c1 ts a0 a1 tl0 tl1):(Bu m c0 c1 ts a0 a1 tl0 tl1).a1=a1:=rfl
lemma HX(m c0 c1 ts a0 a1 tl0 tl1):(Bu m c0 c1 ts a0 a1 tl0 tl1).tl0=tl0:=rfl
lemma HY(m c0 c1 ts a0 a1 tl0 tl1):(Bu m c0 c1 ts a0 a1 tl0 tl1).tl1=tl1:=rfl
def Bv(a m:Nat):L:=beq (land a m) m
def I5(a m:Nat):L:=beq (land a m) m
def G4(a m:Nat):L:=!beq (land a m) 0
def Dm(w:EW)(d a:L):Nat :=
 match d,a with|false,false=>w.p02 | false,true=>w.p13 | true,false=>w.p20 | true,true=>w.p31
def Ko(w:EW)(d a:L):Nat :=
 match d,a with|false,false=>lor w.p01 w.p12 | false,true=>lor w.p10 w.p03 | true,false=>lor w.p23 w.p30 | true,true=>lor w.p32 w.p21
def Kp(w:EW)(d a:L):Nat :=
 match d,a with|false,false=>lor w.p03 w.p32 | false,true=>lor w.p12 w.p23 | true,false=>lor w.p21 w.p10 | true,true=>lor w.p30 w.p01
def CO(w:EW)(d:L):Nat :=
 match d with|true=>lor w.p21 w.p30 | false=>lor w.p03 w.p12
def MO(w:EW)(a b:L):Nat :=
 match a,b with
 | false,true=>lor (lor w.p01 w.p03) (lor w.p21 w.p23)
 | true,false=>lor (lor w.p10 w.p12) (lor w.p30 w.p32)
 | _,_=>0
def Ei(b:Nat)(w:EW)(d a:L):L:=Bv b (Dm w d a)||Bv b (Ko w d a)||Bv b (Kp w d a)
def Gp(a:Nat)(w:EW)(b c:L):L:=let m:=MO w b c;!beq m 0&&I5 a m
def Bs(b:Cfg)(e f:Nat):L :=
 Gp f ew0 K b.tl0||Gp f ew0 K b.a0||Gp f ew0 b.a0 b.tl0 ||
 Gp f ew1 K b.tl1||Gp f ew1 K b.a1||Gp f ew1 b.a1 b.tl1 ||
 (b.a0&&b.a1&&Bv e (lor ew0.p20 ew1.p02)) ||
 (beq b.c0 1&&I5 f (Dm ew0 K b.a0)) ||
 (beq b.c0 2&&(Bv e (Dm ew0 K b.a0)||(G4 f (Ko ew0 K b.a0)&&G4 f (Kp ew0 K b.a0)))) ||
 (beq b.c1 1&&I5 f (Dm ew1 Q b.a1)) ||
 (beq b.c1 2&&(Bv e (Dm ew1 Q b.a1)||(G4 f (Ko ew1 Q b.a1)&&G4 f (Kp ew1 Q b.a1)))) ||
 match b.mode with
 | .m0 | .m1 | .m2 | .m3 =>
  Bv e (CO ew0 K)||Bv e (CO ew0 Q)||Bv e (CO ew1 K)||Bv e (CO ew1 Q) ||
  (beq b.c0 2&&(Bv e (Dm ew0 K (!b.a0))||Bv e ew1.p02||Bv e ew1.p13)) ||
  (beq b.c1 2&&(Bv e (Dm ew1 Q (!b.a1))||Bv e ew0.p20||Bv e ew0.p31)) ||
  let g (w:EW) (d a:L) (c:Nat):=match c with|1=>Bv e (Dm w d a) | _=>Ei e w d a
  (g ew0 K K b.c0&&g ew0 Q K b.c1) ||
  (g ew0 K Q b.c0&&g ew0 Q Q b.c1) ||
  (g ew1 K K b.c0&&g ew1 Q K b.c1) ||
  (g ew1 K Q b.c0&&g ew1 Q Q b.c1)
 | .m4 =>
  Bv e (CO ew0 K)||Bv e (CO ew0 Q)||Bv e (CO ew1 K)||Bv e (CO ew1 Q) ||
  I5 f (Dm ew0 Q (!b.a0))||Bv e (Dm ew0 K (!b.a0))||Bv e (Dm ew0 Q b.a0) ||
  Bv e ew1.p02||Bv e ew1.p13||Bv e ew1.p20||Bv e ew1.p31
 | .m5 =>
  Bv e (CO ew0 K)||Bv e (CO ew0 Q)||Bv e (CO ew1 K)||Bv e (CO ew1 Q) ||
  I5 f (Dm ew1 K (!b.a1))||Bv e (Dm ew1 K b.a1)||Bv e (Dm ew1 Q (!b.a1)) ||
  Bv e ew0.p02||Bv e ew0.p13 ||
  (beq b.c1 2&&(Ei e ew0 Q K||Ei e ew0 Q Q||Ei e ew1 Q (!b.a1))) ||
  Bv e ew0.p20||Bv e ew0.p31
 | .m6 =>
  Bv e (CO ew0 K)||Bv e (CO ew0 Q)||Bv e (CO ew1 Q)||G4 f (CO ew1 K) ||
  Ei e ew0 Q K||Ei e ew0 Q Q
 | .m7 =>
  Bv e (CO ew1 K)||Bv e (CO ew1 Q)||Bv e (CO ew0 K)||G4 f (CO ew0 Q) ||
  Ei e ew1 K K||Ei e ew1 K Q
def AC(a b c p:Nat)(k:Nat->Nat->Nat->L->L):L:=bif !beq (land a p) 0 then k a b c Q else bif !beq (land b p) 0 then k a b c K else k (lor a p) b c Q&&k a (lor b p) c K
def wW(a:Cfg)(g h e:Nat)(is3:L)(k:Nat->Nat->Nat->Nat->L):L :=
 let f:=bif is3 then mod (div e 8) 8 else mod e 8
 match f with
 | 0 =>
  let b:=bif is3 then(bif a.ts then a.noW0 else a.noW1)else a.noW0
  let mul:=bif is3 then 8 else 1
  let c (v:Nat):=k g h (add e (Nat.mul v mul)) v
  (bif b then Q else c 1)&&c 2&&c 3&&(bif b then Q else c 4)
 | v=>k g h e v
def wQ(a:Cfg)(i j g:Nat)(e:L)(k:Nat->Nat->Nat->Nat->L):L :=
 let h:=bif e then div g 1024 else mod (div g 64) 16
 match h with
 | 0 =>
  let f:=bif e then(bif a.ts then a.noW1 else a.noW0)else a.noW1
  let b:=bif e then(bif a.ts then a.noW0 else a.noW1)else a.noW0
  let mul:=bif e then 1024 else 64
  let c (v:Nat):=k i j (add g (Nat.mul v mul)) v
  (bif f then Q else c 1)&&c 2&&c 3&&(bif f then Q else c 4) &&
  c 5&&(bif b then Q else c 6)&&(bif b then Q else c 7) &&
  c 8&&c 9&&(bif b then Q else c 10)
 | v=>k i j g v
structure RdC where
 cfg:Cfg
 w0:EW
 w1:EW
 is3:L
 canQR:L
def RdC.qEff(r:RdC)(b c a:Nat)(k:Nat->Nat->Nat->Nat->L->L):L:=wQ r.cfg b c a r.is3 λb c a q=>bif !r.is3&&r.canQR&&(beq q 5||beq q 6)then AC b c a JM λb c a e=>bif e then k b c a 0 Q else k b c a q K else bif beq q 2 then AC b c a (bif r.is3 then MN else MM) λb c a h=>k b c a 2 h else k b c a q K
def HZ(r:RdC)(j c e a:Nat)(k:Nat->Nat->Nat->VN->L):L :=
 AC c e a r.w0.p02 λc e a b=>bif b then k c e a ⟨1,K,0,Q,Q⟩else
 AC c e a r.w1.p02 λc e a b=>bif b then k c e a ⟨1,K,0,Q,Q⟩else
 AC c e a r.w1.p03 λc e a b=>bif b then k c e a ⟨1,Q,0,Q,Q⟩else
 let f (c e a:Nat):L :=
  wW r.cfg c e a r.is3 λc e a w =>
   match w with
   | 1=>k c e a (bif beq j 2 then⟨0,K,0,K,K⟩else⟨1,K,0,K,Q⟩)
   | 2=>k c e a ⟨1,K,1,K,Q⟩
   | 3=>k c e a ⟨2,K,0,K,Q⟩
   | 4=>k c e a (bif beq j 2 then⟨0,K,0,K,K⟩else⟨2,K,1,K,Q⟩)
   | _=>k c e a ⟨0,K,0,K,K⟩
 AC c e a r.w1.p01 λc e a i =>
 bif !i then f c e a else
 AC c e a r.w1.p12 λc e a g=>bif g then k c e a ⟨2,K,0,Q,Q⟩else
 AC c e a r.w1.p13 λc e a h=>bif h then k c e a ⟨2,Q,0,Q,Q⟩else
 f c e a
def DY(r:RdC)(m l:Nat)(i:L)(j f:Nat)(h:L)
 (c e a:Nat) (k:Nat->Nat->Nat->VM->L):L :=
 let g (c e a d1 tw10:Nat) (v1 nl1:L):L :=
  bif JL nl1 (!i)then k c e a ⟨d1,K,f,tw10,v1,Q⟩
  else bif !i then
   AC c e a r.w1.p01 λc e a b=>bif b then k c e a ⟨add d1 1,K,f,tw10,v1,Q⟩else
   AC c e a r.w1.p03 λc e a b=>bif b then k c e a ⟨add d1 1,Q,f,tw10,Q,Q⟩else k c e a AQ
  else
   AC c e a r.w1.p10 λc e a b=>bif b then k c e a ⟨add d1 1,K,f,tw10,v1,Q⟩else
   AC c e a r.w1.p12 λc e a b=>bif b then k c e a ⟨add d1 1,Q,f,tw10,Q,Q⟩else k c e a AQ
 AC c e a (bif i then r.w1.p30 else r.w1.p20) λc e a b=>bif b then g c e a (add j 1) 0 h K else
 AC c e a (bif i then r.w1.p31 else r.w1.p21) λc e a b=>bif b then g c e a (add j 1) 0 h Q else
 AC c e a r.w0.p31 λc e a b=>bif b then g c e a (add j 1) 0 h i else
 match l with
 | 1=>bif beq m 2 then k c e a AQ else g c e a (add j 1) 0 K i
 | 2=>g c e a (add j 1) 1 K i
 | 3=>g c e a (add j 2) 0 K i
 | 4=>bif beq m 2 then k c e a AQ else g c e a (add j 2) 1 K i
 | _=>k c e a AQ
def EP(r:RdC)(a c e:Nat)(k:Nat->Nat->Nat->L->L):L:=AC a c e r.w1.p02 λa c e b=>bif b then k a c e Q else AC a c e r.w1.p03 λa c e b=>bif b then k a c e Q else AC a c e r.w1.p01 λa c e b=>bif !b then k a c e K else AC a c e r.w1.p12 λa c e b=>bif b then k a c e Q else AC a c e r.w1.p13 k
def Fr(r:RdC)(x U:Nat)(t s:L)(a e c:Nat)(k:Nat->Nat->Nat->VM->L):L:=let g (a e c:Nat):L:=AC a e c r.w0.p01 λa e c A=>bif A then k a e c ⟨1,K,0,0,K,Q⟩else AC a e c r.w0.p03 λa e c n=>bif n then k a e c ⟨1,Q,0,0,Q,Q⟩else AC a e c r.w0.p21 λa e c m=>AC a e c r.w0.p23 λa e c j=>bif !m&&!j then k a e c AQ else HZ r x a e c λa e c q=>bif !q.ok then k a e c AQ else let l (a e c:Nat) (pick21:L):L:=let w:=bif pick21 then K else j;bif !q.l1 then k a e c ⟨add q.d 1,w,q.twQs,0,bif w then q.vis0 else Q,Q⟩else let v:=add q.d 1;bif !w then AC a e c r.w1.p10 λa e c b=>bif b then k a e c ⟨add v 1,K,q.twQs,0,Q,Q⟩else AC a e c r.w1.p12 λa e c b=>bif b then k a e c ⟨add v 1,Q,q.twQs,0,Q,Q⟩else AC a e c r.w1.p32 λa e c b=>bif b then k a e c ⟨add (add v x) 1,Q,q.twQs,0,Q,Q⟩else AC a e c r.w1.p30 λa e c b=>bif b then k a e c ⟨add (add v x) 1,K,q.twQs,0,Q,Q⟩else r.qEff a e c λa e c f h=>bif h then k a e c ⟨2,K,0,1,Q,Q⟩else bif ble 7 f then bif(beq f 7||beq f 10)&&beq x 2 then k a e c AQ else k a e c ⟨bif ble f 8 then 2 else 3,K,0,bif beq f 8||beq f 10 then 1 else 0,Q,Q⟩else k a e c AQ else AC a e c r.w1.p32 λa e c b=>bif b then k a e c ⟨add v 1,Q,q.twQs,0,q.vis0,Q⟩else AC a e c r.w1.p30 λa e c b=>bif b then k a e c ⟨add v 1,K,q.twQs,0,Q,Q⟩else AC a e c r.w1.p12 λa e c z=>let i (a e c:Nat):L:=r.qEff a e c λa e c f h=>bif h then k a e c ⟨2,Q,0,1,K,Q⟩else bif beq f 5||beq f 6 then AC a e c r.w1.p10 λa e c O=>bif !O||(beq f 6&&beq x 2)then k a e c AQ else AC a e c r.w0.p20 λa e c y=>bif y then AC a e c r.w1.p03 λa e c o=>k a e c ⟨add (bif o then 1 else 2) 5,Q,0,0,beq f 5,Q⟩else AC a e c r.w0.p30 λa e c G=>bif !G then k a e c AQ else AC a e c r.w1.p03 λa e c o=>k a e c ⟨add (bif o then 1 else 2) 6,Q,0,0,beq f 5,Q⟩else bif ble 7 f then bif(beq f 7||beq f 10)&&beq x 2 then k a e c AQ else k a e c ⟨bif ble f 8 then 2 else 3,Q,0,bif beq f 8||beq f 10 then 1 else 0,K,Q⟩else DY r U f Q v q.twQs Q a e c k;bif !z then i a e c else AC a e c r.w1.p01 λa e c b=>bif b then k a e c ⟨3,Q,0,0,Q,Q⟩else AC a e c r.w1.p03 λa e c b=>bif !b then i a e c else AC a e c r.w0.p20 λa e c b=>bif b then k a e c ⟨4,Q,0,0,Q,Q⟩else AC a e c r.w0.p30 λa e c b=>bif b then k a e c ⟨5,Q,0,0,Q,Q⟩else i a e c;bif !m then l a e c K else bif !q.l1 then l a e c t else AC a e c r.w1.p32 λa e c S=>bif S then l a e c K else AC a e c r.w1.p30 λa e c R=>l a e c (!R);bif !s then g a e c else AC a e c r.w0.p03 λa e c n=>bif n then k a e c ⟨1,Q,0,0,Q,Q⟩else AC a e c r.w0.p02 λa e c P=>bif !P then g a e c else AC a e c r.w0.p21 λa e c m=>bif m then k a e c ⟨2,K,0,0,Q,Q⟩else AC a e c r.w0.p23 λa e c j=>bif j then k a e c ⟨2,Q,0,0,Q,Q⟩else g a e c
def Fs(r:RdC)(A Y:Nat)(i z:L)(a e c:Nat)(k:Nat->Nat->Nat->VM->L):L:=AC a e c r.w0.p01 λa e c y=>AC a e c r.w1.p01 λa e c m=>bif y&&m then bif !z then k a e c ⟨2,K,0,0,K,Q⟩else AC a e c r.w1.p03 λa e c b=>bif b then k a e c ⟨2,Q,0,0,Q,Q⟩else AC a e c r.w0.p03 λa e c b=>bif b then k a e c ⟨2,Q,0,0,Q,Q⟩else AC a e c r.w1.p02 λa e c l=>let P (a e c:Nat):L:=AC a e c r.w0.p02 λa e c t=>let O (a e c:Nat):L:=let R (a e c:Nat):L:=bif t then AC a e c r.w0.p23 λa e c b=>bif b then k a e c ⟨3,Q,0,0,Q,Q⟩else k a e c ⟨2,K,0,0,K,Q⟩else k a e c ⟨2,K,0,0,K,Q⟩;bif l then AC a e c r.w1.p23 λa e c b=>bif b then k a e c ⟨3,Q,0,0,Q,Q⟩else R a e c else R a e c;bif t then AC a e c r.w0.p21 λa e c b=>bif b then k a e c ⟨3,K,0,0,Q,Q⟩else O a e c else O a e c;bif l then AC a e c r.w1.p21 λa e c b=>bif b then k a e c ⟨3,K,0,0,Q,Q⟩else P a e c else P a e c else AC a e c r.w0.p03 λa e c G=>bif G&&m then k a e c ⟨2,Q,0,0,Q,Q⟩else AC a e c r.w1.p03 λa e c x=>bif y&&x then k a e c ⟨2,Q,0,0,Q,Q⟩else bif G then AC a e c r.w1.p23 λa e c b=>bif b then k a e c ⟨2,Q,0,0,Q,Q⟩else AC a e c r.w1.p21 λa e c b=>bif b then k a e c ⟨2,K,0,0,Q,Q⟩else bif !x then k a e c AQ else AC a e c r.w0.p23 λa e c b=>bif b then k a e c ⟨2,Q,0,0,Q,Q⟩else AC a e c r.w0.p21 λa e c b=>bif b then k a e c ⟨2,K,0,0,Q,Q⟩else k a e c ⟨add Y 2,Q,0,0,Q,Q⟩else bif x then AC a e c r.w0.p23 λa e c b=>bif b then k a e c ⟨2,Q,0,0,Q,Q⟩else AC a e c r.w0.p21 λa e c b=>bif b then k a e c ⟨2,K,0,0,Q,Q⟩else k a e c AQ else bif y then AC a e c r.w1.p21 λa e c g=>bif i&&g then k a e c ⟨add A 2,K,0,0,Q,Q⟩else AC a e c r.w1.p23 λa e c h=>bif h then k a e c ⟨add A 2,Q,0,0,Q,Q⟩else bif g then k a e c ⟨add A 2,K,0,0,Q,Q⟩else k a e c AQ else AC a e c r.w0.p21 λa e c o=>AC a e c r.w0.p23 λa e c s=>bif !o&&!s then k a e c AQ else let n (a e c:Nat):L:=HZ r A a e c λa e c q=>bif !q.ok then k a e c AQ else AC a e c r.w1.p23 λa e c h=>bif !q.l1&&(!s||i)&&o&&h then k a e c ⟨add q.d 2,K,q.twQs,0,Q,Q⟩else let j (a e c:Nat) (pick21:L):L:=let S:=bif pick21 then K else s;bif q.l1 then k a e c ⟨add q.d 1,S,q.twQs,0,bif S then q.vis0 else Q,Q⟩else let U:=add q.d 1;bif !S then bif m then k a e c ⟨add U 1,K,q.twQs,0,Q,Q⟩else bif h then k a e c ⟨add (add U A) 1,Q,q.twQs,0,Q,Q⟩else AC a e c r.w1.p21 λa e c g=>bif g then k a e c ⟨add (add U A) 1,K,q.twQs,0,Q,Q⟩else k a e c AQ else bif h then k a e c ⟨add U 1,Q,q.twQs,0,q.vis0,Q⟩else AC a e c r.w1.p21 λa e c g=>bif g then k a e c ⟨add U 1,K,q.twQs,0,Q,Q⟩else bif !m then k a e c AQ else AC a e c r.w1.p13 λa e c b=>bif b then k a e c ⟨3,Q,0,0,Q,Q⟩else r.qEff a e c λa e c f v=>bif v then k a e c ⟨3,Q,0,1,K,Q⟩else bif beq f 5||beq f 6 then bif beq f 6&&beq A 2 then k a e c AQ else AC a e c r.w0.p20 λa e c V=>bif V then AC a e c r.w1.p02 λa e c l=>k a e c ⟨add (bif l then 1 else 2) 5,Q,0,0,beq f 5,Q⟩else AC a e c r.w0.p30 λa e c X=>bif !X then k a e c AQ else AC a e c r.w1.p02 λa e c l=>k a e c ⟨add (bif l then 1 else 2) 6,Q,0,0,beq f 5,Q⟩else bif ble 7 f then bif(beq f 7||beq f 10)&&beq A 2 then k a e c AQ else k a e c ⟨bif ble f 8 then 3 else 4,Q,0,bif beq f 8||beq f 10 then 1 else 0,K,Q⟩else DY r Y f K U q.twQs Q a e c k;bif !o then j a e c K else bif q.l1 then j a e c i else bif h then j a e c K else AC a e c r.w1.p21 λa e c g=>j a e c (!g);bif !m then AC a e c r.w1.p21 λa e c g=>AC a e c r.w1.p23 λa e c h=>bif !g&&!h then k a e c AQ else n a e c else AC a e c r.w0.p02 λa e c t=>let w (a e c:Nat):L:=HZ r A a e c λa e c q=>bif !q.ok then k a e c AQ else bif i&&o then k a e c ⟨add q.d 2,K,q.twQs,0,Q,Q⟩else bif s then k a e c ⟨add q.d 2,Q,q.twQs,0,q.vis0,Q⟩else k a e c ⟨add q.d 2,K,q.twQs,0,Q,Q⟩;bif t then w a e c else EP r a e c λa e c cf=>bif !cf then w a e c else n a e c
def Ej(r:RdC)(q:L)(m:Nat)(o:L)(n:Nat)(h g:L)
 (a f c:Nat) (k:Nat->Nat->Nat->VM->L):L :=
 match q,o with
 | false,false=>k a f c ⟨0,K,0,0,K,Q⟩
 | false,true =>
  let e (a f c:Nat):L :=
   AC a f c r.w1.p01 λa f c l =>
   bif l then k a f c ⟨1,K,0,0,K,Q⟩else
   AC a f c r.w1.p03 λa f c i =>
   bif i then k a f c ⟨1,Q,0,0,Q,Q⟩else
   AC a f c r.w1.p23 λa f c b=>bif b then k a f c ⟨add m 1,Q,0,0,Q,Q⟩else
   AC a f c r.w1.p21 λa f c b=>bif b then k a f c ⟨add m 1,K,0,0,Q,Q⟩else k a f c AQ
  bif !g then e a f c else
  AC a f c r.w1.p03 λa f c i =>
  bif i then k a f c ⟨1,Q,0,0,Q,Q⟩else
  AC a f c r.w1.p02 λa f c j =>
  bif !j then e a f c else
  AC a f c r.w1.p21 λa f c b=>bif b then k a f c ⟨2,K,0,0,Q,Q⟩else
  AC a f c r.w1.p23 λa f c b=>bif b then k a f c ⟨2,Q,0,0,Q,Q⟩else e a f c
 | true,false=>Fr r m n h g a f c k
 | true,true=>Fs r m n h g a f c k
def CY(r:RdC)(f i:Nat)(h:L)(c e a:Nat)(k:Nat->Nat->Nat->VL->L):L :=
 AC c e a r.w1.p02 λc e a b=>bif b then k c e a ⟨add f 1,Q,0,K,Q⟩else
 AC c e a r.w1.p03 λc e a b=>bif b then k c e a ⟨add f 1,Q,0,Q,Q⟩else
 let j (c e a:Nat):L :=
  let g:=wW r.cfg c e a r.is3 λc e a w =>
   match w with
   | 1=>k c e a (bif beq i 2 then B4 else⟨add f 1,Q,0,K,Q⟩)
   | 2=>k c e a ⟨add f 1,Q,1,K,Q⟩
   | 3=>k c e a ⟨add f 2,Q,0,K,Q⟩
   | 4=>k c e a (bif beq i 2 then B4 else⟨add f 2,Q,1,K,Q⟩)
   | _=>k c e a B4
  bif !h then g else
  let l:=bif r.is3 then mod (div a 8) 8 else mod a 8
  bif !beq l 0 then g else
  g &&
  (AC c e a r.w0.p02 λc e a b=>bif b then k c e a B4 else
   AC c e a r.w0.p03 λc e a b=>bif b then k c e a B4 else
   AC c e a r.w0.p01 λc e a b=>bif !b then Q else
   AC c e a r.w0.p12 λc e a b=>bif b then k c e a B4 else
   AC c e a r.w0.p13 λc e a b=>bif b then k c e a B4 else Q)
 AC c e a r.w1.p01 λc e a b=>bif !b then j c e a else
 AC c e a r.w1.p12 λc e a b=>bif b then k c e a ⟨add f 2,Q,0,K,Q⟩else
 AC c e a r.w1.p13 λc e a b=>bif b then k c e a ⟨add f 2,Q,0,Q,Q⟩else j c e a
def FW(r:RdC)(a:L)(h e g c:Nat)(k:Nat->Nat->Nat->VL->L):L:=bif !a then k e g c ⟨0,K,0,K,Q⟩else AC e g c r.w0.p01 λe g c b=>bif b then k e g c ⟨1,K,0,K,Q⟩else AC e g c r.w0.p03 λe g c b=>bif b then k e g c ⟨1,Q,0,K,Q⟩else AC e g c r.w0.p21 λe g c i=>AC e g c r.w0.p23 λe g c j=>bif !i&&!j then k e g c B4 else let l:=!i;AC e g c r.w0.p02 λe g c b=>bif b then k e g c ⟨2,l,0,K,Q⟩else CY r 0 h K e g c λe g c f=>k e g c (bif !f.ok then B4 else⟨add f.d 1,l,f.twQs,f.ol,Q⟩)
def Ex(r:RdC)(a:L)(h e g c:Nat)(k:Nat->Nat->Nat->VL->L):L:=bif !a then AC e g c r.w0.p02 λe g c b=>bif b then k e g c ⟨1,Q,0,K,Q⟩else AC e g c r.w0.p01 λe g c b=>bif b then AC e g c r.w0.p12 λe g c l=>bif l then k e g c ⟨2,Q,0,K,Q⟩else CY r 0 h Q e g c k else CY r 0 h Q e g c k else AC e g c r.w0.p03 λe g c b=>bif b then k e g c ⟨1,Q,0,K,Q⟩else AC e g c r.w0.p01 λe g c i=>bif i then AC e g c r.w0.p13 λe g c b=>bif b then k e g c ⟨2,Q,0,K,Q⟩else CY r 1 h Q e g c k else AC e g c r.w0.p23 λe g c j=>bif !j then k e g c B4 else AC e g c r.w0.p02 λe g c b=>bif b then k e g c ⟨2,Q,0,K,Q⟩else CY r 0 h K e g c λe g c f=>k e g c (bif !f.ok then B4 else⟨add f.d 1,Q,f.twQs,f.ol,Q⟩)
def IQ(a c e:Nat)(w:EW)(f:L)(k:Nat->Nat->Nat->L->L):L:=bif !f then k a c e K else AC a c e w.p03 λa c e b=>bif !b then k a c e K else AC a c e w.p01 λa c e b=>bif b then k a c e K else AC a c e w.p23 λa c e b=>k a c e (!b)
def IR(a c e:Nat)(w:EW)(f:L)(k:Nat->Nat->Nat->L->L):L:=bif !f then k a c e K else AC a c e w.p21 λa c e b=>bif !b then k a c e K else AC a c e w.p01 λa c e b=>bif b then k a c e K else AC a c e w.p23 λa c e b=>k a c e (!b)
def L1(c e a:Nat)(w:EW)(f i g:L)(h:Nat->Nat->Nat->Ug Nat->L):L:=bif JL f i then h c e a (T 1)else let l:=bif f then w.p10 else w.p01;let j:=bif f then w.p32 else w.p23;let k:=bif f then w.p12 else w.p03;let m:=bif f then w.p30 else w.p21;AC c e a l λc e a b=>bif b then h c e a (T 1)else AC c e a j λc e a b=>bif b then h c e a (T 1)else AC c e a k λc e a b=>bif b then h c e a (T (bif g then 2 else 0))else AC c e a m λc e a b=>bif b then h c e a (T (bif g then 0 else 2))else h c e a Uj
def CP(c x:Nat):Nat:=bif beq c 2 then add x x else x
def KX(b a:Nat):Nat:=bif beq b 1||beq a 1 then 1 else 2
def FK(l:Cfg)(t R:VM)(g f i h A s m:Nat)(w:L)
 (o n:VL) (S:Nat) (Y:EW) (v:L) (b e c:Nat) (k:Nat->Nat->Nat->L->L):L :=
 bif !o.ok||!n.ok then k b e c K else
 let P:=o.sh;let U:=xor l.ts n.sh;let z:=o.ol;let x:=xor v n.ol
 L1 b e c Y z x Q λb e c q =>
 match q with
 | none=>k b e c K
 | some r =>
  let j (b e c s1Tw:Nat):L :=
   let a (b e c s3Tw:Nat):L :=
    bif !ble (add (add o.d n.d) (CP S (sub (add (add (add (add m s1Tw) s3Tw) r) P.toNat) U.toNat))) (add 11 (CP S 5))then k b e c K
    else
     let y:=bif P&&!U then 0 else 1
     let O:=add (bif beq t.twQs o.twQs then 0 else bif !beq t.twQs 0 then g else o.twQs) f
     let G:=add (bif beq R.twQs n.twQs then 0 else bif !beq R.twQs 0 then i else n.twQs) h
     k b e c (ble (add (CP l.c1 (sub (sub (add (add (add (add y 4) O) G) t.sh.toNat) r) w.toNat)) A) s)
   bif beq n.twQs 0 then a b e c 0 else bif l.ts then wW l b e c Q λb e c V=>a b e c (bif beq V 4 then 0 else 1)else a b e c 1
  bif beq o.twQs 0 then j b e c 0 else wW l b e c K λb e c X=>j b e c (bif beq X 4 then 0 else 1)
def Gq(e:Cfg)(f:VM)(a b c:Nat)(k:Nat->Nat->Nat->Nat->L):L:=bif beq f.twQs 0 then k a b c 0 else wW e a b c K λa b c g=>k a b c (bif beq g 4 then 0 else 1)
def Ft(f:RdC)(e:VM)(a b c:Nat)(k:Nat->Nat->Nat->Nat->L):L:=bif beq e.tw10 0 then k a b c 0 else f.qEff a b c λa b c q _=>k a b c (bif beq q 10 then 0 else 1)
def Fu(a:Cfg)(h:RdC)(f:VM)(c e b:Nat)(k:Nat->Nat->Nat->Nat->L):L:=bif beq f.tw10 0 then k c e b 0 else h.qEff c e b λc e b q g=>k c e b (bif(!a.ts&&((beq q 2&&!g)||beq q 4))||(a.ts&&beq q 10)then 0 else 1)
def E8(e:Cfg)(f:VM)(a b c:Nat)(k:Nat->Nat->Nat->Nat->L):L:=bif beq f.twQs 0 then k a b c 0 else bif e.ts then wW e a b c Q λa b c g=>k a b c (bif beq g 4 then 0 else 1)else k a b c 1
def Fv(h:Cfg)(a:Nat)(f:L)(c e b:Nat)(k:Nat->Nat->Nat->Nat->L):L:=bif beq a 1&&f then wQ h c e b K λc e b g=>bif beq g 5||beq g 6 then AC c e b JM λc e b i=>k c e b (bif i then 1 else 0)else k c e b 1 else k c e b a
def Gr(f:RdC)(e:VM)(b c a:Nat)(k:Nat->Nat->Nat->Nat->L):L:=bif beq e.tw10 0 then k b c a 0 else f.qEff b c a λb c a q g=>k b c a (bif(beq q 2&&!g)||beq q 4 then 0 else 1)
def H0(e:Cfg)(f:VM)(a b c:Nat)(k:Nat->Nat->Nat->Nat->L):L:=bif beq f.twQs 0 then k a b c 0 else bif !e.ts then wW e a b c Q λa b c g=>k a b c (bif beq g 4 then 0 else 1)else k a b c 1
def Gs(a:Cfg)(h:RdC)(f:VM)(c e b:Nat)(k:Nat->Nat->Nat->Nat->L):L:=bif beq f.tw10 0 then k c e b 0 else h.qEff c e b λc e b q g=>k c e b (bif(a.ts&&((beq q 2&&!g)||beq q 4))||(!a.ts&&beq q 10)then 0 else 1)
def Jp(b:Cfg)(a:VM)(c e f:Nat)(k:Nat->Nat->Nat->L->L):L:=bif b.ts&&beq a.twQs 1 then wW b c e f Q λc e f g=>k c e f (beq g 2)else k c e f K
def DH(a:Cfg)(n w:VM)(c b e f r l k:Nat)(A m:L)(h i j g:Nat):L:=bif ble (add (CP a.c1 (sub (add (add (add (add (add g c) b) e) f) n.sh.toNat) m.toNat)) l) k||Bs a h i then Q else let v:RdC:=⟨a,ew1,ew0,K,K⟩;let z:RdC:=⟨a,a.ew1r,a.ew0r,Q,K⟩;FW v a.a1 a.c0 h i j λh i j O=>FW z A r h i j λh i j q=>FK a n w c b e f l k g m O q a.c1 ew0 a.tl0 h i j λh i j x=>bif x then Q else Ex v a.a1 a.c0 h i j λh i j S=>FK a n w c b e f l k g m S q a.c1 ew0 a.tl0 h i j λh i j V=>bif V then Q else AC h i j (Dm ew0 Q (!a.a0)) λh i j s=>bif !s then Bs a h i else let o:RdC:=⟨a,ew0,ew1,K,K⟩;let P:RdC:=⟨a,a.ew0r,a.ew1r,Q,K⟩;FW P (xor (!a.a0) a.tl0) r h i j λh i j t=>Ex o (!a.a0) a.c0 h i j λh i j U=>FK a n w c b e f l k g m U t 1 ew1 a.tl1 h i j λh i j R=>bif R then Q else FW o (!a.a0) a.c0 h i j λh i j G=>FK a n w c b e f l k g m G t 1 ew1 a.tl1 h i j λh i _wq y=>y||Bs a h i
def DN(a:Cfg)(O P:RdC)(v w:VM)(r:L)(x s:Nat)(y t:L)(h j i:Nat):L :=
 let l:=match a.mode with|.m7=>Q | _=>K
 Gq a v h j i λh j i e =>
 Ft O v h j i λh j i c =>
 Fu a P w h j i λh j i f =>
 E8 a w h j i λh j i b =>
 let m:=bif l then a.tl1.toNat else add (bif beq a.c1 1 then 1 else a.ts.toNat) a.tl0.toNat
 let o:=add 12 (CP a.c1 4)
 bif ble (add (CP a.c1 (sub (add (add (add (add (add (add m 4) e) c) b) f) v.sh.toNat) t.toNat)) s) o then Q else
 Fv a b r h j i λh j i k =>
 let n:=bif l then ew1 else ew0
 let G:=bif l then a.tl1 else a.tl0
 let q:=bif l then 4 else add 4 (bif beq a.c1 1 then 1 else a.ts.toNat)
 let g:=DH a v w e c k f x s o y t
 IR h j i n G λh j i A =>
 IQ h j i n G λh j i R =>
 bif R then AC h j i n.p21 λh j i z=>g h j i (sub (add q A.toNat) (!z).toNat)
 else g h j i (add q A.toNat)
def Ht(b:Cfg)(s G:VM)(f e c g v q l:Nat)(y:L)
 (n m:VL) (h j i:Nat) (k:Nat->Nat->Nat->L->L):L :=
 bif !n.ok||!m.ok then k h j i K else
 let O:=n.sh;let P:=xor b.ts m.sh;let t:=n.ol;let z:=xor b.tl1 m.ol
 L1 h j i ew1 t z K λh j i o =>
 match o with
 | none=>k h j i K
 | some r =>
  let a (h j i s3Tw:Nat):L :=
   bif !ble (add (add n.d m.d) (CP b.c0 (sub (add (add (add (add l n.twQs) s3Tw) r) P.toNat) O.toNat))) (add 11 (CP b.c0 5))then k h j i K
   else
    let x:=bif !O&&P then 0 else 1
    let A:=add (bif beq s.twQs n.twQs then 0 else bif !beq s.twQs 0 then f else n.twQs) e
    let w:=add (bif beq G.twQs m.twQs then 0 else bif !beq G.twQs 0 then c else m.twQs) g
    k h j i (ble (add (CP b.c0 (sub (sub (add (add (add (add x 4) A) w) y.toNat) r) s.sh.toNat)) v) q)
  bif beq m.twQs 0 then a h j i 0 else bif !b.ts then wW b h j i Q λh j i R=>a h j i (bif beq R 4 then 0 else 1)else a h j i 1
def EX(f:Cfg)(P R:RdC)(t v:VM)(q:L)(c b a e o m l:Nat)(r A n:L)(i j k h:Nat):L:=let g (i j k:Nat):L:=DN f P R t v q o m A n i j k;bif ble (add (CP f.c0 (sub (add (add (add (add (add h c) b) a) e) n.toNat) t.sh.toNat)) m) l then g i j k else bif Bs f i j then Q else let x:RdC:=⟨f,ew0,ew1,K,K⟩;let s:RdC:=⟨f,f.ew0r,f.ew1r,Q,K⟩;FW x f.a0 f.c0 i j k λi j k O=>FW s r o i j k λi j k z=>Ht f t v c b a e m l h n O z i j k λi j k w=>bif w then g i j k else bif !f.ts then Ex s r o i j k λi j k y=>Ht f t v c b a e m l h n O y i j k λi j k G=>bif G then g i j k else Bs f i j else Bs f i j
def CZ(a:Cfg)(A G:RdC)(v y:VM)(n:L)(w s:Nat)(z x t:L)(h j i:Nat):L :=
 let k:=match a.mode with|.m6=>Q | _=>K
 let e:=v.twQs
 Gr A v h j i λh j i c =>
 H0 a y h j i λh j i b =>
 Gs a G y h j i λh j i f =>
 let l:=bif k then a.tl0.toNat else add (bif beq a.c0 1 then 1 else 0) a.tl1.toNat
 let r:=add 12 (CP a.c0 4)
 let m (h j i:Nat):L:=DN a A G v y n w s x t h j i
 bif ble (add (CP a.c0 (sub (add (add (add (add (add (add l 4) e) c) b) f) t.toNat) v.sh.toNat)) s) r then m h j i else
 let o:=bif k then ew0 else ew1
 let P:=bif k then a.tl0 else a.tl1
 let q:=bif k then 4 else add 4 (bif beq a.c0 1 then 1 else 0)
 let g:=EX a A G v y n e c b f w s r z x t
 IQ h j i o P λh j i R =>
 IR h j i o P λh j i S =>
 bif S then AC h j i o.p03 λh j i O=>g h j i (sub (add q R.toNat) (!O).toNat)
 else g h j i (add q R.toNat)
def Gd(a:Cfg)(c e f:Nat):L:=let q:RdC:=bif !a.ts then⟨a,a.ew1r,a.ew0r,Q,K⟩else⟨a,a.ew0r,a.ew1r,Q,K⟩;let l:=xor a.a0 a.tl0;let n:=xor a.a1 a.tl1;let g (p21 ps1:L) (c e f:Nat) (k:Nat->Nat->Nat->VM->L):L:=bif !a.ts then Ej q n a.c1 l a.c0 p21 ps1 c e f k else Ej q l a.c0 n a.c1 p21 ps1 c e f k;g K K c e f λc e f b=>bif !b.ok then Q else Jp a b c e f λc e f h=>let r:RdC:=⟨a,ew0,ew1,K,h⟩;Ej r a.a0 a.c0 a.a1 a.c1 (ble 7 b.d) (ble 7 b.d&&!b.freeOpp) c e f λc e f j=>bif !j.ok then Q else let i (c e f:Nat) (p3:VM):L:=bif !p3.ok then Q else let o:=xor a.ts p3.sh;let m:=add j.d p3.d;bif !ble (add m (KX a.c0 a.c1)) 12 then Bs a c e else bif JL j.sh o&&!j.freeOpp&&!p3.freeOpp&&!ble (add m (add a.c0 a.c1)) 12 then Bs a c e else CZ a r q j p3 h (bif !a.ts then a.c1 else a.c0) m l n o c e f;bif ble 7 j.d then g Q (!j.freeOpp) c e f i else i c e f b
def Gt(m:M3C)(h g:Nat)(f e:L):Nat×Nat :=
 let c:=0;let a:=0
 let j:=Dm ew0 K f;let i:=Dm ew1 Q e
 let c:=bif beq h 1 then lor c j else c
 let a:=bif beq h 2 then lor a j else a
 let c:=bif beq g 1 then lor c i else c
 let a:=bif beq g 2 then lor a i else a
 let b:=match m with|.m0 | .m1 | .m2 | .m3=>Q | _=>K
 let a:=bif b&&beq h 1&&beq g 1 then lor (lor a (Dm ew0 Q f)) (Dm ew1 K e)else a
 let a:=bif b&&beq h 2 then lor a (lor (lor ew0.p02 ew0.p13) (lor ew1.p02 ew1.p13))else a
 let a:=bif b&&beq g 2 then lor a (lor (lor ew0.p20 ew0.p31) (lor ew1.p20 ew1.p31))else a
 match m with
 | .m4=>(lor c (Dm ew0 Q (!f)),
         lor a (lor (lor (Dm ew0 K (!f)) (Dm ew0 Q f)) (lor (lor ew1.p02 ew1.p13) (lor ew1.p20 ew1.p31))))
 | .m5=>(lor c (Dm ew1 K (!e)),
         lor a (lor (lor (Dm ew1 K e) (Dm ew1 Q (!e))) (lor (lor ew0.p02 ew0.p13) (lor ew0.p20 ew0.p31))))
 | .m6=>(lor c (lor ew1.p03 ew1.p12),lor a (lor ew0.p20 ew0.p31))
 | .m7=>(lor c (lor ew0.p21 ew0.p30),lor a (lor ew1.p02 ew1.p13))
 | _=>(c,a)
def CH(m:M3C)(e c:Nat)(h g f b a:L):L:=let(tM,fM):=Gt m e c g f;Gd (Bu m e c h g f b a) tM fM 0
def Ce(a b c:ℕ):Prop:=land a c=a/\land b c=0
def Ca(c p:ℕ)(b:L):Prop:=∃k,p=2 ^ k/\c.testBit k=b
structure EWMatches (w : EW) (e : At) (c : ℕ) : Prop where
 b01:Ca c w.p01 (F e 0 1)
 b02:Ca c w.p02 (F e 0 2)
 b03:Ca c w.p03 (F e 0 3)
 b10:Ca c w.p10 (F e 1 0)
 b12:Ca c w.p12 (F e 1 2)
 b13:Ca c w.p13 (F e 1 3)
 b20:Ca c w.p20 (F e 2 0)
 b21:Ca c w.p21 (F e 2 1)
 b23:Ca c w.p23 (F e 2 3)
 b30:Ca c w.p30 (F e 3 0)
 b31:Ca c w.p31 (F e 3 1)
 b32:Ca c w.p32 (F e 3 2)
abbrev VP:=EWMatches
def KL(a b:At)(e f c:L):ℕ->L
 | 0=>F a 0 1 | 1=>F a 0 2 | 2=>F a 0 3 | 3=>F a 1 0
 | 4=>F a 1 2 | 5=>F a 1 3 | 6=>F a 2 0 | 7=>F a 2 1
 | 8=>F a 2 3 | 9=>F a 3 0 | 10=>F a 3 1 | 11=>F a 3 2
 | 12=>F b 0 1 | 13=>F b 0 2 | 14=>F b 0 3 | 15=>F b 1 0
 | 16=>F b 1 2 | 17=>F b 1 3 | 18=>F b 2 0 | 19=>F b 2 1
 | 20=>F b 2 3 | 21=>F b 3 0 | 22=>F b 3 1 | 23=>F b 3 2
 | 24=>e | 25=>f | 26=>c | _=>K
def CB(f:ℕ->L):ℕ->ℕ
 | 0=>0
 | n+1=>CB f n+if f n then 2 ^ n else 0
lemma HI(f:ℕ->L)(n:ℕ):CB f n<2 ^ n:=by{induction n with| zero=>{simp[CB]} | succ n a=>{simp only[CB,Nat.pow_succ];split_ifs<;>omega}}
lemma As(f:ℕ->L)(n k:ℕ)(o:k<n):(CB f n).testBit k=f k:=by{induction n with| zero=>{omega} | succ n g=>{simp only[CB];have c:=HI f n;by_cases e:k=n;{subst e;rw[Nat.testBit_eq_decide_div_mod_eq];split_ifs with b;{have i:(CB f k+2 ^ k) / 2 ^ k=1:=by{rw[Nat.add_div_right _ (Nat.two_pow_pos k),Nat.div_eq_of_lt c]};rw[i,b];rfl};{have l:CB f k / 2 ^ k=0:=Nat.div_eq_of_lt c;simp only[Nat.add_zero,l];cases h:f k;rfl;exact Vx h b}};{have hk':k<n:=by{omega};rw[<-g hk'];split_ifs;{rw[Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq];have a:2 ^ n=2 ^ k*2 ^ (n-k):=by{rw[<-Nat.pow_add,Nat.add_sub_of_le (by omega)]};have j:2 ∣ 2 ^ (n-k):=dvd_pow_self 2 (by omega);rw[a,Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)];obtain⟨q,m⟩:=j;rw[m,Nat.add_mul_mod_self_left]};{simp}}}}
lemma KM(e f:At)(b c a:L) :
 VP ew0 e (CB (KL e f b c a) 27) :=
 ⟨⟨0,rfl,As _ 27 0 (by omega)⟩,⟨1,rfl,As _ 27 1 (by omega)⟩,
  ⟨2,rfl,As _ 27 2 (by omega)⟩,⟨3,rfl,As _ 27 3 (by omega)⟩,
  ⟨4,rfl,As _ 27 4 (by omega)⟩,⟨5,rfl,As _ 27 5 (by omega)⟩,
  ⟨6,rfl,As _ 27 6 (by omega)⟩,⟨7,rfl,As _ 27 7 (by omega)⟩,
  ⟨8,rfl,As _ 27 8 (by omega)⟩,⟨9,rfl,As _ 27 9 (by omega)⟩,
  ⟨10,rfl,As _ 27 10 (by omega)⟩,⟨11,rfl,As _ 27 11 (by omega)⟩⟩
lemma KN(f e:At)(b c a:L) :
 VP ew1 e (CB (KL f e b c a) 27) :=
 ⟨⟨12,rfl,As _ 27 12 (by omega)⟩,⟨13,rfl,As _ 27 13 (by omega)⟩,
  ⟨14,rfl,As _ 27 14 (by omega)⟩,⟨15,rfl,As _ 27 15 (by omega)⟩,
  ⟨16,rfl,As _ 27 16 (by omega)⟩,⟨17,rfl,As _ 27 17 (by omega)⟩,
  ⟨18,rfl,As _ 27 18 (by omega)⟩,⟨19,rfl,As _ 27 19 (by omega)⟩,
  ⟨20,rfl,As _ 27 20 (by omega)⟩,⟨21,rfl,As _ 27 21 (by omega)⟩,
  ⟨22,rfl,As _ 27 22 (by omega)⟩,⟨23,rfl,As _ 27 23 (by omega)⟩⟩
lemma G5{w:EW}{e:At}{c:ℕ}(h:VP w e c)(b a:L):VP (KK b a w) (Bb e b a) c:=by{(cases b<;>cases a);exact⟨h.b10,h.b20,h.b30,h.b01,h.b21,h.b31,h.b02,h.b12,h.b32,h.b03,h.b13,h.b23⟩;exact⟨h.b01,h.b31,h.b21,h.b10,h.b30,h.b20,h.b13,h.b03,h.b23,h.b12,h.b02,h.b32⟩;exact⟨h.b32,h.b02,h.b12,h.b23,h.b03,h.b13,h.b20,h.b30,h.b10,h.b21,h.b31,h.b01⟩;exact⟨h.b23,h.b13,h.b03,h.b32,h.b12,h.b02,h.b31,h.b21,h.b01,h.b30,h.b20,h.b10⟩}
lemma Bc(a b i:ℕ):(land a b).testBit i=(a.testBit i&&b.testBit i):=by{change(a &&& b).testBit i=_;exact Nat.testBit_and a b i}
lemma FL(a b i:ℕ):(lor a b).testBit i=(a.testBit i||b.testBit i):=by{change(a ||| b).testBit i=_;exact Nat.testBit_or a b i}
lemma Ek{a b:ℕ}:beq a b=Q↔a=b:=by
 induction a generalizing b with
 | zero=>cases b<;>simp[beq]
 | succ a c=>cases b with|zero=>simp[beq] | succ b=>simp[beq,c]
lemma EY(a b:ℕ):beq a b=(a==b):=by{cases h:beq a b<;>cases c:(a==b)<;>simp_all}
lemma Gu{a b:ℕ}:ble a b=Q↔a<=b:=by
 induction a generalizing b with
 | zero=>cases b<;>simp[ble]
 | succ a c=>cases b with|zero=>simp[ble] | succ b=>simp[ble,c]
lemma B2{x k:ℕ}:land x (2 ^ k)≠0↔x.testBit k=Q:=by{constructor;({intro a;(by_contra f;have hf':x.testBit k=K:=by{cases h:x.testBit k<;>simp_all});apply a;apply Vi;intro i;rw[Bc,VE,Vj];by_cases b:k=i;{subst b;simp[hf']};{simp[b]}});{intro c e;have:=Vw (λz=>z.testBit k) e;rw[Bc,VE,Vj,c]at this;simp at this}}
lemma KY{f j G c p:ℕ}{b:L}{k:ℕ->ℕ->ℕ->L->L}{P:Prop}(g:Ce f j c)(O:Ca c p b)(h:AC f j G p k=Q)(v:∀tM' fM',Ce tM' fM' c->k tM' fM' G b=Q->P):P:=by{obtain⟨a,rfl,e⟩:=O;dsimp only[AC]at h;cases t:(!beq (land f (2 ^ a)) 0);{rw[t]at h;simp only[Vs]at h;cases w:(!beq (land j (2 ^ a)) 0);{rw[w]at h;simp only[Vs,and_eq_true]at h;cases b;{refine v f (lor j (2 ^ a)) ⟨g.1,?_⟩ h.2;apply Vi;intro i;rw[Bc,FL,VE,Vj];have m:=Vw (λz=>z.testBit i) g.2;rw[Bc,Vj]at m;by_cases r:a=i;{subst r;simp[e]};{simp[r,m]}};{refine v (lor f (2 ^ a)) j ⟨?_,g.2⟩ h.1;apply Vi;intro i;rw[Bc,FL,VE];have q:=Vw (λz=>z.testBit i) g.1;rw[Bc]at q;by_cases r:a=i;{subst r;simp[e]};{simp[r,q]}}};{rw[w]at h;simp only[Vt]at h;have n:land j (2 ^ a)≠0:=by{intro A;rw[A]at w;simp at w};have x:=B2.mp n;have l:=Vw (λz=>z.testBit a) g.2;rw[Bc,Vj,x,U0]at l;rw[l]at e;subst e;exact v f j g h}};{rw[t]at h;simp only[Vt]at h;have s:land f (2 ^ a)≠0:=by{intro A;rw[A]at t;simp at t};have y:=B2.mp s;have o:=Vw (λz=>z.testBit a) g.1;rw[Bc,y,U0]at o;rw[o]at e;subst e;exact v f j g h}}
lemma Dn{a j c m:ℕ}(f:Ce a j c)(h:Bv a m=Q):land c m=m:=by{have g:land a m=m:=Ek.mp h;apply Vi;intro i;have b:=Vw (λz=>z.testBit i) g;have e:=Vw (λz=>z.testBit i) f.1;rw[Bc]at b e ⊢;cases k:m.testBit i<;>cases n:a.testBit i<;>cases l:c.testBit i<;>simp_all}
lemma I6{k a c m:ℕ}(g:Ce k a c)(h:I5 a m=Q):land c m=0:=by{have j:land a m=m:=Ek.mp h;apply Vi;intro i;have b:=Vw (λz=>z.testBit i) j;have f:=Vw (λz=>z.testBit i) g.2;rw[Bc,Vj]at f ⊢;rw[Bc]at b;cases l:m.testBit i<;>cases e:a.testBit i<;>cases n:c.testBit i<;>simp_all}
lemma G6{g a c m:ℕ}(o:Ce g a c)(h:G4 a m=Q):land c m≠m:=by{have b:land a m≠0:=by{intro n;simp only[G4,n]at h;exact Uk h};intro e;apply b;apply Vi;intro i;have l:=Vw (λz=>z.testBit i) e;have f:=Vw (λz=>z.testBit i) o.2;rw[Bc,Vj]at f ⊢;rw[Bc]at l;cases q:m.testBit i<;>cases j:a.testBit i<;>cases k:c.testBit i<;>simp_all}
lemma Bl{c p:ℕ}{b:L}(f:Ca c p b):(land c p=p↔b=Q)/\(land c p=0↔b=K):=by{obtain⟨k,rfl,a⟩:=f;constructor;{constructor;{intro h;have:=Vw (λz=>z.testBit k) h;rw[Bc,Nat.testBit_two_pow_self,a,UZ]at this;exact this};{intro h;apply Vi;intro i;rw[Bc,VE];by_cases e:k=i;subst e;simp[a,h];simp[e]}};{constructor;{intro h;have:=Vw (λz=>z.testBit k) h;rw[Bc,Nat.testBit_two_pow_self,Vj,a,UZ]at this;exact this};{intro h;apply Vi;intro i;rw[Bc,VE,Vj];by_cases e:k=i;subst e;simp[a,h];simp[e]}}}
lemma Ey{c m1 m2:ℕ}:land c (lor m1 m2)=lor m1 m2↔land c m1=m1/\land c m2=m2:=by{constructor;({intro h;constructor;({apply Vi;intro i;have g:=Vw (λz=>z.testBit i) h;rw[Bc,FL]at g;rw[Bc];cases j:c.testBit i<;>cases a:m1.testBit i<;>cases f:m2.testBit i<;>simp_all});{apply Vi;intro i;have g:=Vw (λz=>z.testBit i) h;rw[Bc,FL]at g;rw[Bc];cases j:c.testBit i<;>cases a:m1.testBit i<;>cases f:m2.testBit i<;>simp_all}});{rintro⟨a,f⟩;apply Vi;intro i;have e:=Vw (λz=>z.testBit i) a;have b:=Vw (λz=>z.testBit i) f;rw[Bc]at e b;rw[Bc,FL];cases j:c.testBit i<;>cases k:m1.testBit i<;>cases l:m2.testBit i<;>simp_all}}
lemma FM{c m1 m2:ℕ}:land c (lor m1 m2)=0↔land c m1=0/\land c m2=0:=by{constructor;({intro h;constructor;({apply Vi;intro i;have g:=Vw (λz=>z.testBit i) h;rw[Bc,FL,Vj]at g;rw[Bc,Vj];cases j:c.testBit i<;>cases a:m1.testBit i<;>cases f:m2.testBit i<;>simp_all});{apply Vi;intro i;have g:=Vw (λz=>z.testBit i) h;rw[Bc,FL,Vj]at g;rw[Bc,Vj];cases j:c.testBit i<;>cases a:m1.testBit i<;>cases f:m2.testBit i<;>simp_all}});{rintro⟨a,f⟩;apply Vi;intro i;have e:=Vw (λz=>z.testBit i) a;have b:=Vw (λz=>z.testBit i) f;rw[Bc,Vj]at e b;rw[Bc,FL,Vj];cases j:c.testBit i<;>cases k:m1.testBit i<;>cases l:m2.testBit i<;>simp_all}}
def C1(e:At)(d a:L):L :=
 match d,a with|false,false=>F e 0 2 | false,true=>F e 1 3 | true,false=>F e 2 0 | true,true=>F e 3 1
def HJ(e:At)(d a:L):L :=
 match d,a with|false,false=>F e 0 1&&F e 1 2 | false,true=>F e 1 0&&F e 0 3 | true,false=>F e 2 3&&F e 3 0 | true,true=>F e 3 2&&F e 2 1
def HK(e:At)(d a:L):L :=
 match d,a with|false,false=>F e 0 3&&F e 3 2 | false,true=>F e 1 2&&F e 2 3 | true,false=>F e 2 1&&F e 1 0 | true,true=>F e 3 0&&F e 0 1
def Cg(e:At)(d a:L):L:=C1 e d a||HJ e d a||HK e d a
def Ch(e:At)(d:L):L:=match d with|true=>F e 2 1&&F e 3 0 | false=>F e 0 3&&F e 1 2
def Cb(e:At)(a b:L):L :=
 match a,b with
 | false,true=>F e 0 1||F e 0 3||F e 2 1||F e 2 3
 | true,false=>F e 1 0||F e 1 2||F e 3 0||F e 3 2
 | _,_=>Q
def CQ(m:M3C)(i g:ℕ)(f e j h:L)(b c:At):Prop :=
 Cb b K j=Q/\Cb b K f=Q/\Cb b f j=Q /\
 Cb c K h=Q/\Cb c K e=Q/\Cb c e h=Q /\
 ¬(f=Q/\e=Q/\F b 2 0=Q/\F c 0 2=Q) /\
 (i=1->C1 b K f=Q) /\
 (i=2->C1 b K f=K/\(HJ b K f=Q\/HK b K f=Q)) /\
 (g=1->C1 c Q e=Q) /\
 (g=2->C1 c Q e=K/\(HJ c Q e=Q\/HK c Q e=Q)) /\
 match m with
 | .m0 | .m1 | .m2 | .m3 =>
  Ch b K=K/\Ch b Q=K/\Ch c K=K/\Ch c Q=K /\
  (i=2->C1 b K (!f)=K/\F c 0 2=K/\F c 1 3=K) /\
  (g=2->C1 c Q (!e)=K/\F b 2 0=K/\F b 3 1=K) /\
  (∀a,¬((if i=1 then C1 b K a else Cg b K a)=Q/\(if g=1 then C1 b Q a else Cg b Q a)=Q)) /\
  (∀a,¬((if i=1 then C1 c K a else Cg c K a)=Q/\(if g=1 then C1 c Q a else Cg c Q a)=Q))
 | .m4 =>
  Ch b K=K/\Ch b Q=K/\Ch c K=K/\Ch c Q=K /\
  C1 b Q (!f)=Q/\C1 b K (!f)=K/\C1 b Q f=K /\
  F c 0 2=K/\F c 1 3=K/\F c 2 0=K/\F c 3 1=K
 | .m5 =>
  Ch b K=K/\Ch b Q=K/\Ch c K=K/\Ch c Q=K /\
  C1 c K (!e)=Q/\C1 c K e=K/\C1 c Q (!e)=K /\
  F b 0 2=K/\F b 1 3=K/\F b 2 0=K/\F b 3 1=K /\
  (g=2->Cg b Q K=K/\Cg b Q Q=K/\Cg c Q (!e)=K)
 | .m6 =>
  Ch b K=K/\Ch b Q=K/\Ch c Q=K/\Ch c K=Q /\
  Cg b Q K=K/\Cg b Q Q=K
 | .m7 =>
  Ch c K=K/\Ch c Q=K/\Ch b K=K/\Ch b Q=Q /\
  Cg c K K=K/\Cg c K Q=K
def Gv(a:L)(w:ℕ):Prop:=(w=1/\a=K)\/w=2\/w=3\/(w=4/\a=K)
def CR(a:L)(b c:At)(w:ℕ):Prop:=Gv a w\/(w=0/\(Al b=Q\/Al c=Q))
lemma FX{a:L}{c e:At}{w:ℕ}(h:CR a c e w):CR a e c w:=h.imp_right λ⟨f,b⟩=>⟨f,b.symm⟩
lemma DI{a:L}{e f:At}{w:ℕ}(h:CR a e f w)(b:w≠0):Gv a w:=h.elim id λ⟨c,_⟩=>Vx c b
lemma C9{a:L}{e c:At}{w:ℕ}(h:CR a e c w)
 (i:Al e=K) (g:Al c=K):Gv a w :=
 h.elim id λ⟨_,b⟩=>by obtain f | f:=b<;>simp_all
lemma Do(a c:At)(b:ℕ):(A6 a c b 0).twQs=0:=by{dsimp only[A6];split_ifs<;>first|rfl|simp_all}
def Da(b a:L)(q:ℕ):Prop:=(q=1/\b=K)\/q=2\/q=3\/(q=4/\b=K)\/q=5\/(q=6/\a=K)\/(q=7/\a=K)\/q=8\/q=9\/(q=10/\a=K)
def BX(c a:L)(q:ℕ)(e b:L):ℕ×L:=if !c&&a&&(q==5||q==6)then if b then(0,Q)else(q,K)else if q==2 then(2,e)else(q,K)
def Cc(e:At)(a:L):L:=a&&F e 0 3&&!F e 0 1&&!F e 2 3
def Cd(e:At)(a:L):L:=a&&F e 2 1&&!F e 0 1&&!F e 2 3
def EF(e:At)(a c b:L):Ug ℕ := if a==c then T 1 else if F e (if a then 1 else 0) (if a then 0 else 1)||F e (if a then 3 else 2) (if a then 2 else 3)then T 1 else if F e (if a then 1 else 0) (if a then 2 else 3)then T (if b then 2 else 0)else if F e (if a then 3 else 2) (if a then 0 else 1)then T (if b then 0 else 2)else Uj
def Fe(q:ℕ)(l n:L)(s:At)(r:ℕ)(k j:VM)(c b a e:ℕ)(h:ℤ)(g f:VL):Prop:=g.ok=Q/\f.ok=Q/\∃co1:ℕ,EF s g.ol (xor n f.ol) K=T co1/\co1<=2/\let i:ℕ := if f.twQs=0 then 0 else if !l&&r==4 then 0 else 1;let o:ℕ := (if k.twQs=g.twQs then 0 else if k.twQs≠0 then c else g.twQs)+b;let m:ℕ := (if j.twQs=f.twQs then 0 else if j.twQs≠0 then a else f.twQs)+e;(g.d:ℤ)+f.d+q*(h+g.twQs+i+((co1:ℤ)-1)+(xor l f.sh).toNat-g.sh.toNat)<=11/\((k.d+j.d:ℕ):ℤ)+q*((if !g.sh&&xor l f.sh then -1 else 0)-((co1:ℤ)-1)+o+m+(xor l j.sh).toNat-k.sh.toNat)<=12
def C3(w s:ℕ)(m o:L)(t:At)(v r:ℕ)(l k:VM)(b a c e:ℕ)(h:ℤ)(g f:VL):Prop:=g.ok=Q/\f.ok=Q/\∃co1:ℕ,EF t g.ol (xor o f.ol) Q=T co1/\co1<=2/\let i:ℕ := if g.twQs=0 then 0 else if v==4 then 0 else 1;let j:ℕ := if f.twQs=0 then 0 else if m&&r==4 then 0 else 1;let q:ℕ := (if l.twQs=g.twQs then 0 else if l.twQs≠0 then b else g.twQs)+a;let n:ℕ := (if k.twQs=f.twQs then 0 else if k.twQs≠0 then c else f.twQs)+e;(g.d:ℤ)+f.d+s*(h+i+j+((co1:ℤ)-1)+g.sh.toNat-(xor m f.sh).toNat)<=11/\((l.d+k.d:ℕ):ℤ)+w*((if g.sh&&!(xor m f.sh)then -1 else 0)-((co1:ℤ)-1)+q+n+l.sh.toNat-(xor m k.sh).toNat)<=12
@[local simp] lemma BJ(a b:ℕ):beq a b=(a==b):=EY a b
@[local simp] lemma Fw(a b:ℕ):ble a b=decide (a<=b):=by{cases h:ble a b;exact Eq.symm (decide_eq_false λc=>Uk (h.symm.trans (Gu.mpr c)));exact Eq.symm (Vr (Gu.mp h))}
@[local simp] lemma G7(a b:L):JL a b=(a==b):=by cases a<;>cases b<;>rfl
@[local simp] lemma Bm(a b:ℕ):add a b=a+b:=rfl
@[local simp] lemma G8(a b:ℕ):sub a b=a-b:=rfl
@[local simp] lemma KZ(a b:ℕ):Nat.mul a b=a*b:=rfl
@[local simp] lemma Fx(a b:ℕ):div a b=a / b:=rfl
@[local simp] lemma EQ(a b:ℕ):mod a b=a % b:=rfl
lemma Aw{α}(b:L)(x y:α):(bif b then x else y)=if b=true then x else y:=by cases b<;>rfl
lemma I7{α β}(c:L)(a b:α)(f:α->β):(bif c then f a else f b)=f (bif c then a else b):=by cases c<;>rfl
lemma EG{b f g:L}(h:(bif b then f else g)=Q):(b=Q/\f=Q)\/(b=K/\g=Q):=by cases b;exact Ae ⟨rfl,h⟩;exact Uf ⟨rfl,h⟩
lemma Cr(a b:ℕ):land a b=land b a :=
 Vi λi=>by simp only[Bc,Bool.and_comm]
lemma Ge{a b c}:land (lor a b) c=lor a b↔land a c=a/\land b c=b:=by{rw[Cr,Ey,Cr c a,Cr c b]}
lemma Ds{a b c}:land (lor a b) c=0↔land a c=0/\land b c=0:=by{rw[Cr,FM,Cr c a,Cr c b]}
lemma A8{w e c}(b:VP w e c)(d a:L):Ca c (Dm w d a) (C1 e d a):=by{cases d<;>cases a;exact b.b02;exact b.b13;exact b.b20;exact b.b31}
lemma EH{a b p q c}(e:Ca c p a)(f:Ca c q b):land c (lor p q)=lor p q↔(a&&b)=Q:=by{rw[Ey,Uw];exact and_congr (Bl e).1 (Bl f).1}
lemma HL{w e c}(b:VP w e c)(d a:L):land c (Ko w d a)=Ko w d a↔HJ e d a=Q:=by{cases d<;>cases a;exact EH b.b01 b.b12;exact EH b.b10 b.b03;exact EH b.b23 b.b30;exact EH b.b32 b.b21}
lemma HM{w e c}(b:VP w e c)(d a:L):land c (Kp w d a)=Kp w d a↔HK e d a=Q:=by{cases d<;>cases a;exact EH b.b03 b.b32;exact EH b.b12 b.b23;exact EH b.b21 b.b10;exact EH b.b30 b.b01}
lemma HN{w e c}(a:VP w e c)(d:L):land c (CO w d)=CO w d↔Ch e d=Q:=by{cases d;exact EH a.b03 a.b12;exact EH a.b21 a.b30}
lemma EZ{tM fM c w e d a}(f:Ce tM fM c)(b:VP w e c)(h:Ei tM w d a=Q):Cg e d a=Q:=by{simp only[Ei,Cg,or_eq_true]at h ⊢;obtain(h|h)|h:=h;exact Uf (Uf ((Bl (A8 b d a)).1.mp (Dn f h)));exact Uf (Ae ((HL b d a).mp (Dn f h)));exact Ae ((HM b d a).mp (Dn f h))}
lemma Jd{tM fM c w e l0 l1}(g:Ce tM fM c)(a:VP w e c)(h:Gp fM w l0 l1=Q):Cb e l0 l1=K:=by{have b:∀{p1 p2 p3 p4 b1 b2 b3 b4},Ca c p1 b1->Ca c p2 b2->Ca c p3 b3->Ca c p4 b4->I5 fM (lor (lor p1 p2) (lor p3 p4))=Q->(b1||b2||b3||b4)=K:=λi l k j f=>by{have s:=I6 g f;simp only[FM]at s;simp[(Bl i).2.mp s.1.1,(Bl l).2.mp s.1.2,(Bl k).2.mp s.2.1,(Bl j).2.mp s.2.2]};(cases l0<;>cases l1<;>simp only[Gp,MO,Cb]at h ⊢);{simp at h};{exact b a.b01 a.b03 a.b21 a.b23 (UU.mp h).2};exact b a.b10 a.b12 a.b30 a.b32 (UU.mp h).2;{simp at h}}
lemma HC{m:M3C}{c0 c1:ℕ}{ts a0 a1 ak ad:L}{e0 e1:At}{q G c:ℕ}
 (i:VP ew0 e0 c) (j:VP ew1 e1 c) (x:Ce q G c)
 (hv:CQ m c0 c1 a0 a1 ak ad e0 e1):Bs (Bu m c0 c1 ts a0 a1 ak ad) q G=K:=by
 refine UT.mpr λh=>?_
 have l:∀{p b},Ca c p b->Bv q p=Q->b=K->False:=λhb s y=>by rw[(Bl hb).1.mp (Dn x s)]at y;exact Uk y
 have aF:∀{p b},Ca c p b->I5 G p=Q->b=Q->False:=λhb y s=>by rw[(Bl hb).2.mp (I6 x y)]at s;exact Uk s
 have o:∀{w e d},VP w e c->Bv q (CO w d)=Q->Ch e d=K->False:=λt s y=>by rw[(HN t _).mp (Dn x s)]at y;exact Uk y
 have pT:∀{w e d a},VP w e c->Ei q w d a=Q->Cg e d a=K->False:=λt s y=>by rw[EZ x t s]at y;exact Uk y
 have S:∀{w e l0 l1},VP w e c->Gp G w l0 l1=Q->Cb e l0 l1=Q->False:=λt y s=>by rw[Jd x t y]at s;exact Uk s
 have aa:∀{w e d a},VP w e c->(C1 e d a=K/\(HJ e d a=Q\/HK e d a=Q)) ->
  (Bv q (Dm w d a)=Q\/G4 G (Ko w d a)=Q/\G4 G (Kp w d a)=Q)->False:=by
  rintro w e d a t ⟨r,v⟩ (s|⟨ha,hb⟩)
  . exact l (A8 t d a) s r
  . exact v.elim (λh=>G6 x ha ((HL t d a).mpr h)) (λh=>G6 x hb ((HM t d a).mpr h))
 have aj:∀{U wB R eB dA},VP U R c->VP wB eB c ->
  (Ch R K=K/\Ch R Q=K/\Ch eB (!dA)=K/\Ch eB dA=Q/\Cg R (!dA) K=K/\Cg R (!dA) Q=K) ->
  (Bv q (CO U K)||Bv q (CO U Q)||Bv q (CO wB (!dA))||G4 G (CO wB dA)||Ei q U (!dA) K||Ei q U (!dA) Q)=Q->False:=by
  rintro U wB R eB dA z ae ⟨a,b,c',d,e,f⟩ hh;simp only[or_eq_true]at hh
  obtain(((((h|h)|h)|h)|h)|h):=hh <;>
   first|exact o z h a|exact o z h b|exact o ae h c'|exact G6 x h ((HN ae dA).mpr d)|exact pT z h e|exact pT z h f
 obtain⟨aC,aG,aB,as,aH,av,ax,ap,aI,au,aD,k⟩:=hv
 dsimp only[Bs,Bu]at h;simp only[or_eq_true,and_eq_true,BJ,Vp]at h
 obtain((((((((((h|h)|h)|h)|h)|h)|⟨⟨aE,ar⟩,aq⟩)|⟨rfl,P⟩)|⟨rfl,P⟩)|⟨rfl,P⟩)|⟨rfl,P⟩)|h:=h
 . exact S i h aC
 . exact S i h aG
 . exact S i h aB
 . exact S j h as
 . exact S j h aH
 . exact S j h av
 . have h':=Ey.mp (Dn x aq);exact ax ⟨aE,ar,(Bl i.b20).1.mp h'.1,(Bl j.b02).1.mp h'.2⟩
 . exact aF (A8 i ..) P (ap rfl)
 . exact aa i (aI rfl) P
 . exact aF (A8 j ..) P (au rfl)
 . exact aa j (aD rfl) P
 . cases m with
   | m0 | m1 | m2 | m3 =>
    obtain⟨a,b,c',d,X,ag,ai,V⟩:=k
    have A:∀{w e d a cv},VP w e c->(match cv with|1=>Bv q (Dm w d a) | _=>Ei q w d a)=Q->(if cv=1 then C1 e d a else Cg e d a)=Q:=by
     intro w e d a cv t O;cases cv with|zero=>exact EZ x t O | succ n=>cases n with
      | zero=>exact(Bl (A8 t ..)).1.mp (Dn x O) | succ _=>exact EZ x t O
    simp only[or_eq_true,and_eq_true,Vp]at h
    obtain(((((h|h)|h)|h)|⟨rfl,h⟩)|⟨rfl,h⟩)|(((⟨r,v⟩|⟨r,v⟩)|⟨r,v⟩)|⟨r,v⟩):=h
    . exact o i h a
    . exact o i h b
    . exact o j h c'
    . exact o j h d
    . obtain⟨x1,x2,Y⟩:=X rfl;obtain(h|h)|h:=h<;>first|exact l (A8 i ..) h x1|exact l j.b02 h x2|exact l j.b13 h Y
    . obtain⟨x1,x2,Y⟩:=ag rfl;obtain(h|h)|h:=h<;>first|exact l (A8 j ..) h x1|exact l i.b20 h x2|exact l i.b31 h Y
    . exact ai K ⟨A i r,A i v⟩
    . exact ai Q ⟨A i r,A i v⟩
    . exact V K ⟨A j r,A j v⟩
    . exact V Q ⟨A j r,A j v⟩
   | m4 =>
    obtain⟨a,b,c',d,e,f,g,r,v,h3,h4⟩:=k;simp only[or_eq_true]at h
    obtain((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h):=h<;>first|exact o i h a|exact o i h b|exact o j h c'|exact o j h d|exact aF (A8 i ..) h e|exact l (A8 i ..) h f|exact l (A8 i ..) h g|exact l j.b02 h r|exact l j.b13 h v|exact l j.b20 h h3|exact l j.b31 h h4
   | m5 =>
    obtain⟨a,b,c',d,e,f,g,r,v,h3,h4,aw⟩:=k;simp only[or_eq_true,and_eq_true,Vp]at h
    obtain(((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|⟨rfl,h⟩)|h)|h):=h
    . exact o i h a
    . exact o i h b
    . exact o j h c'
    . exact o j h d
    . exact aF (A8 j ..) h e
    . exact l (A8 j ..) h f
    . exact l (A8 j ..) h g
    . exact l i.b02 h r
    . exact l i.b13 h v
    . obtain⟨x1,x2,Y⟩:=aw rfl;obtain(h|h)|h:=h<;>first|exact pT i h x1|exact pT i h x2|exact pT j h Y
    . exact l i.b20 h h3
    . exact l i.b31 h h4
   | m6=>dsimp only at k;exact aj (dA:=K) i j k h
   | m7=>dsimp only at k;exact aj (dA:=Q) j i k h
lemma GJ{m:M3C}{c0 c1:ℕ}{a0 a1 R z:L}{e0 X:At}{c:ℕ}
 (g:VP ew0 e0 c) (f:VP ew1 X c) (hv:CQ m c0 c1 a0 a1 R z e0 X) :
 Ce (Gt m c0 c1 a0 a1).1 (Gt m c0 c1 a0 a1).2 c:=by
 have k:∀{p b},Ca c p b->(land p c=p↔b=Q):=λo=>by rw[Cr];exact(Bl o).1
 have i:∀{p b},Ca c p b->(land p c=0↔b=K):=λo=>by rw[Cr];exact(Bl o).2
 have v:land 0 c=0:=by simp
 obtain⟨_,_,_,_,_,_,_,ag,U,ak,r,j⟩:=hv
 have e:Ce (bif beq c1 1 then lor (bif beq c0 1 then lor 0 (Dm ew0 K a0)else 0) (Dm ew1 Q a1)
  else bif beq c0 1 then lor 0 (Dm ew0 K a0)else 0)
  (bif beq c1 2 then lor (bif beq c0 2 then lor 0 (Dm ew0 K a0)else 0) (Dm ew1 Q a1)
  else bif beq c0 2 then lor 0 (Dm ew0 K a0)else 0) c:=by
  simp only[Ce,Aw,BJ,Vp];split_ifs <;>
   simp only[Ge,Ds,v,k (A8 g ..),k (A8 f ..),
    i (A8 g ..),i (A8 f ..),true_and]<;>grind
 dsimp only[Gt];cases m with
 | m0 | m1 | m2 | m3 =>
  obtain⟨_,_,_,_,l,n,A,s⟩:=j;refine⟨e.1,?_⟩
  have V:∀(p:L) {a b},land a c=0->(p=Q->land b c=0)->land (bif p then lor a b else a) c=0:=λp _ _ ha o=>by cases p;exact ha;exact Ds.mpr ⟨ha,o rfl⟩
  refine V _ (V _ ?_ λh=>?_) λh=>?_
  . cases y:beq c0 1;exact e.2
    cases q:beq c1 1;exact e.2
    have e0':=Ek.mp y;have e1':=Ek.mp q
    have ae:=A a0;have ab:=s a1
    simp only[U0,Vt,Ds,e.2,true_and,i (A8 g ..),i (A8 f ..)]
    grind
  . simp only[U0,BJ,Vp]at h;obtain⟨x1,x2,x3⟩:=l h;have x0:=(U h).1
    simp only[Ds,i g.b02,i g.b13,i f.b02,i f.b13];cases a0<;>grind [C1]
  . simp only[U0,BJ,Vp]at h;obtain⟨x1,x2,x3⟩:=n h;have x0:=(r h).1
    simp only[Ds,i g.b20,i g.b31,i f.b20,i f.b31];cases a1<;>grind [C1]
 | m4 =>
  obtain⟨_,_,_,_,G,w,x,S,P,t,O⟩:=j
  exact⟨Ge.mpr ⟨e.1,(k (A8 g ..)).mpr G⟩,by
   simp only[U3,Vs,Ds,e.2,i (A8 g ..),i f.b02,i f.b13,i f.b20,i f.b31];exact⟨trivial,⟨w,x⟩,⟨S,P⟩,t,O⟩⟩
 | m5 =>
  obtain⟨_,_,_,_,G,w,x,S,P,t,O,_⟩:=j
  exact⟨Ge.mpr ⟨e.1,(k (A8 f ..)).mpr G⟩,by
   simp only[U3,Vs,Ds,e.2,i (A8 f ..),i g.b02,i g.b13,i g.b20,i g.b31];exact⟨trivial,⟨w,x⟩,⟨S,P⟩,t,O⟩⟩
 | m6 =>
  obtain⟨_,_,_,Y,p0,p1⟩:=j
  exact⟨by simp only[Ge,e.1,k f.b03,k f.b12];grind [Ch],
   by simp only[U3,Vs,Ds,e.2,i g.b20,i g.b31];grind [Cg,C1]⟩
 | m7 =>
  obtain⟨_,_,_,aa,p0,p1⟩:=j
  exact⟨by simp only[Ge,e.1,k g.b21,k g.b30];grind [Ch],
   by simp only[U3,Vs,Ds,e.2,i f.b02,i f.b13];grind [Cg,C1]⟩
lemma Gf{α}{c:Prop}[Decidable c]{a b:α}{f:α->ℕ}(e:f a=0)(g:f b=0):f (if c then a else b)=0:=by split_ifs<;>assumption
lemma ER(c:At)(b a:ℕ):(B3 c b a 0).twQs=0:=by dsimp only[B3];split_ifs<;>first|rfl|simp_all
lemma Il(e:At)(a:L)(b:ℕ)(c:At):(BI e a b 0 c).twQs=0:=by dsimp only[BI];split_ifs<;>first|rfl|exact ER ..
lemma G9(e:At)(a:L)(b:ℕ)(c:At):(BF e a b 0 c).twQs=0:=by dsimp only[BF];split_ifs<;>first|rfl|exact ER ..
lemma El(g e:At)(f b:ℕ)(h:L)(c:ℕ)(a:L):(AR g e f b h c 0 a).twQs=0:=by unfold AR;dsimp only;repeat' (first|rfl|apply Gf)
lemma Dz(h:At)(a0:L)(c0:ℕ)(g:At)(a1:L)(c1 b:ℕ)(a e c:L):(AI h a0 c0 g a1 c1 0 b a e c).twQs=0:=by{have j:∀q:VN,q.twQs=0->∀sh1,(Bo h g c0 c1 b a q sh1).twQs=0:=λq f _=>by{dsimp only[Bo];repeat' (first|rfl|exact f|(rw[f];exact El ..)|apply Gf)};have i:∀q:VN,q.twQs=0->∀sh1,(Bz h g c0 c1 b a q sh1).twQs=0:=λq f _=>by{dsimp only[Bz];repeat' (first|rfl|exact f|(rw[f];exact El ..)|apply Gf)};(cases a0<;>cases a1);rfl;{dsimp only[AI];repeat' (first|rfl|apply Gf)};{dsimp only[AI,Cp];repeat' (first|rfl|exact Do ..|exact j _ (Do ..) _|apply Gf)};{dsimp only[AI,Cq,BW];repeat' (first|rfl|exact Do ..|exact i _ (Do ..) _|apply Gf)}}
abbrev JN:=ℕ->ℕ->ℕ->L
abbrev BK(α : Type):=ℕ->ℕ->ℕ->α->L
def AF(c:ℕ):ℕ := Nat.xor (2 ^ 27-1) c
def B5(p:ℕ):Prop:=∃i<27,p=2 ^ i
structure c2_EW27 (w : EW) : Prop where
 b01:B5 w.p01
 b02:B5 w.p02
 b03:B5 w.p03
 b10:B5 w.p10
 b12:B5 w.p12
 b13:B5 w.p13
 b20:B5 w.p20
 b21:B5 w.p21
 b23:B5 w.p23
 b30:B5 w.p30
 b31:B5 w.p31
 b32:B5 w.p32
@[local simp] lemma Bt:c2_EW27 ew0 :=
 ⟨⟨0,by decide,rfl⟩,⟨1,by decide,rfl⟩,⟨2,by decide,rfl⟩,⟨3,by decide,rfl⟩,⟨4,by decide,rfl⟩,⟨5,by decide,rfl⟩,
  ⟨6,by decide,rfl⟩,⟨7,by decide,rfl⟩,⟨8,by decide,rfl⟩,⟨9,by decide,rfl⟩,⟨10,by decide,rfl⟩,⟨11,by decide,rfl⟩⟩
@[local simp] lemma By:c2_EW27 ew1 :=
 ⟨⟨12,by decide,rfl⟩,⟨13,by decide,rfl⟩,⟨14,by decide,rfl⟩,⟨15,by decide,rfl⟩,⟨16,by decide,rfl⟩,⟨17,by decide,rfl⟩,
  ⟨18,by decide,rfl⟩,⟨19,by decide,rfl⟩,⟨20,by decide,rfl⟩,⟨21,by decide,rfl⟩,⟨22,by decide,rfl⟩,⟨23,by decide,rfl⟩⟩
@[local simp] lemma BN{w}(h:c2_EW27 w)(b a:L):c2_EW27 (KK b a w):=by{rcases h;cases b<;>cases a<;>constructor<;>assumption}
@[local simp] lemma I8{w}(h:c2_EW27 w)(d a:L):B5 (Dm w d a):=by{cases d<;>cases a;exact h.b02;exact h.b13;exact h.b20;exact h.b31}
@[local simp] lemma MX{b:L}{p q}(a:B5 p)(c:B5 q):B5 (bif b then p else q):=by cases b;exact c;exact a
@[local simp] lemma K0:B5 MM:=⟨24,by omega,rfl⟩
@[local simp] lemma K1:B5 MN:=⟨25,by omega,rfl⟩
@[local simp] lemma Gw:B5 JM:=⟨26,by omega,rfl⟩
lemma Kq{c i:ℕ}(a:i<27):(AF c).testBit i=!c.testBit i:=by{change((2 ^ 27-1) ^^^ c).testBit i=_;rw[Nat.testBit_xor,Nat.testBit_two_pow_sub_one];simp[a]}
lemma Im{c:ℕ}(b:c<2 ^ 27):Ce c (AF c) c:=by{refine⟨Vi λi=>by rw[Bc];simp,Vi λi=>?_⟩;rw[Bc,Vj];by_cases e:i<27;({rw[Kq e];cases c.testBit i<;>rfl});{have a:2 ^ 27<=2 ^ i:=Nat.pow_le_pow_right (by omega) (by omega);simp[Nat.testBit_lt_two_pow (lt_of_lt_of_le b a)]}}
lemma GF{c i a:ℕ}{k:BK L}(j:i<27):AC c (AF c) a (2 ^ i) k=k c (AF c) a (c.testBit i):=by{dsimp only[AC];have b:∀n,n≠0->beq n 0=K:=λn f=>by{cases e:beq n 0;rfl;exact Vx (Ek.mp e) f};cases h:c.testBit i;{have g:land c (2 ^ i)=0:=by{by_contra hne;exact Uk (h.symm.trans (B2.mp hne))};rw[g,b _ (B2.mpr (by rw[Kq j,h];rfl))];rfl};{rw[b _ (B2.mpr h)];rfl}}
lemma DZ{c p e:ℕ}{b:L}{k:BK L}(g:B5 p)(f:Ca c p b):AC c (AF c) e p k=k c (AF c) e b:=by{obtain⟨i,h,rfl⟩:=g;obtain⟨j,l,rfl⟩:=f;have a:i=j:=Nat.pow_right_injective (by omega) l;subst a;exact GF h}
structure c2_Ctx where
 m:M3C
 c0:ℕ
 c1:ℕ
 ts:L
 a0:L
 a1:L
 tl0:L
 tl1:L
 e0:At
 e1:At
 w1:ℕ
 w3:ℕ
 q1:ℕ
 q3:ℕ
 q1h:L
 q3h:L
 qrev:L
 hc0:c0=1\/c0=2
 hc1:c1=1\/c1=2
 hv:CQ m c0 c1 a0 a1 tl0 tl1 e0 e1
 hvw1:CR (Bu m c0 c1 ts a0 a1 tl0 tl1).noW0 e0 e1 w1
 hvw3:CR (if ts then(Bu m c0 c1 ts a0 a1 tl0 tl1).noW0 else(Bu m c0 c1 ts a0 a1 tl0 tl1).noW1) (Bb e0 ts tl0) (Bb e1 ts tl1) w3
 hvq1:Da (Bu m c0 c1 ts a0 a1 tl0 tl1).noW1 (Bu m c0 c1 ts a0 a1 tl0 tl1).noW0 q1
 hvq3:Da (if ts then(Bu m c0 c1 ts a0 a1 tl0 tl1).noW1 else(Bu m c0 c1 ts a0 a1 tl0 tl1).noW0) (if ts then(Bu m c0 c1 ts a0 a1 tl0 tl1).noW0 else(Bu m c0 c1 ts a0 a1 tl0 tl1).noW1) q3
def c2_Ctx.cfg(x:c2_Ctx):Cfg:=Bu x.m x.c0 x.c1 x.ts x.a0 x.a1 x.tl0 x.tl1
def c2_Ctx.c(x:c2_Ctx):ℕ := CB (KL x.e0 x.e1 x.q1h x.q3h x.qrev) 27
def c2_Ctx.e0r(x:c2_Ctx):At:=Bb x.e0 x.ts x.tl0
def c2_Ctx.e1r(x:c2_Ctx):At:=Bb x.e1 x.ts x.tl1
def c2_Ctx.w(x:c2_Ctx)(a:L):ℕ := if a then x.w3 else x.w1
def c2_Ctx.q(x:c2_Ctx)(a:L):ℕ := if a then x.q3 else x.q1
def c2_Ctx.qh(x:c2_Ctx)(a:L):L:=if a then x.q3h else x.q1h
def c2_Ctx.qe(x:c2_Ctx)(r:RdC):ℕ×L:=BX r.is3 r.canQR (x.q r.is3) (x.qh r.is3) x.qrev
def c2_Ctx.rr(x:c2_Ctx):RdC:=bif !x.cfg.ts then⟨x.cfg,x.cfg.ew1r,x.cfg.ew0r,Q,K⟩else⟨x.cfg,x.cfg.ew0r,x.cfg.ew1r,Q,K⟩
lemma c2_Ctx.hw0(x:c2_Ctx):VP ew0 x.e0 x.c:=KM ..
lemma c2_Ctx.hw1(x:c2_Ctx):VP ew1 x.e1 x.c:=KN ..
lemma c2_Ctx.hvq(x:c2_Ctx)(a:L) :
 Da (if a then(if x.cfg.ts then x.cfg.noW1 else x.cfg.noW0)else x.cfg.noW1)
  (if a then(if x.cfg.ts then x.cfg.noW0 else x.cfg.noW1)else x.cfg.noW0) (x.q a):=by cases a;exact x.hvq1;exact x.hvq3
lemma c2_Ctx.hq_b(x:c2_Ctx)(a:L):1<=x.q a/\x.q a<=10:=by{have h:=x.hvq a;obtain⟨h,_⟩|h|h|⟨h,_⟩|h|⟨h,_⟩|⟨h,_⟩|h|h|⟨h,_⟩:=h<;>omega}
lemma c2_Ctx.hw_b(x:c2_Ctx)(a:L):x.w a<=4:=by{dsimp only[c2_Ctx.w];cases a;({obtain(⟨h,_⟩|h|h|⟨h,_⟩)|⟨h,_⟩:=x.hvw1<;>simp only[UV,↓reduceIte]<;>omega});{obtain(⟨h,_⟩|h|h|⟨h,_⟩)|⟨h,_⟩:=x.hvw3<;>simp only[↓reduceIte]<;>omega}}
lemma DJ(x:c2_Ctx){t f:ℕ}(a:Ce t f x.c):Bs x.cfg t f=K:=HC x.hw0 x.hw1 a x.hv
lemma Co(x:c2_Ctx):Bs x.cfg x.c (AF x.c)=K:=DJ x (Im (HI _ 27))
abbrev DO(x:c2_Ctx)(p:ℕ)(b:L):Prop:=∀wq k,AC x.c (AF x.c) wq p k=k x.c (AF x.c) wq b
structure c2_EWBit (x : c2_Ctx) (w : EW) (e : At) : Prop where
 b01:DO x w.p01 (F e 0 1)
 b02:DO x w.p02 (F e 0 2)
 b03:DO x w.p03 (F e 0 3)
 b10:DO x w.p10 (F e 1 0)
 b12:DO x w.p12 (F e 1 2)
 b13:DO x w.p13 (F e 1 3)
 b20:DO x w.p20 (F e 2 0)
 b21:DO x w.p21 (F e 2 1)
 b23:DO x w.p23 (F e 2 3)
 b30:DO x w.p30 (F e 3 0)
 b31:DO x w.p31 (F e 3 1)
 b32:DO x w.p32 (F e 3 2)
lemma E9{x:c2_Ctx}{w:EW}{e:At}(a:VP w e x.c)(h:c2_EW27 w):c2_EWBit x w e:=by{rcases a;rcases h;constructor<;>exact λ_ _=>DZ ‹_› ‹_›}
lemma c2_Ctx.eb0(x:c2_Ctx):c2_EWBit x ew0 x.e0:=E9 x.hw0 Bt
lemma c2_Ctx.eb1(x:c2_Ctx):c2_EWBit x ew1 x.e1:=E9 x.hw1 By
lemma c2_Ctx.eb0r(x:c2_Ctx):c2_EWBit x x.cfg.ew0r x.e0r:=E9 (G5 x.hw0 ..) (BN Bt x.ts x.tl0)
lemma c2_Ctx.eb1r(x:c2_Ctx):c2_EWBit x x.cfg.ew1r x.e1r:=E9 (G5 x.hw1 ..) (BN By x.ts x.tl1)
structure c2_RdOk (x : c2_Ctx) (r : RdC) : Prop where
 hcfg:r.cfg=x.cfg
 h0:c2_EW27 r.w0
 h1:c2_EW27 r.w1
structure c2_RMatch (x : c2_Ctx) (r : RdC) (e0 e1 : At) : Prop where
 hcfg:r.cfg=x.cfg
 h0:c2_EWBit x r.w0 e0
 h1:c2_EWBit x r.w1 e1
 hvw:CR (if r.is3 then(if x.cfg.ts then x.cfg.noW0 else x.cfg.noW1)else x.cfg.noW0) e0 e1 (x.w r.is3)
lemma c2_Ctx.rm0f(x:c2_Ctx)(a:L):c2_RMatch x ⟨x.cfg,ew0,ew1,K,a⟩ x.e0 x.e1:=⟨rfl,x.eb0,x.eb1,x.hvw1⟩
lemma c2_Ctx.rm1f(x:c2_Ctx):c2_RMatch x ⟨x.cfg,ew1,ew0,K,K⟩ x.e1 x.e0:=⟨rfl,x.eb1,x.eb0,FX x.hvw1⟩
lemma c2_Ctx.rm0r(x:c2_Ctx):c2_RMatch x ⟨x.cfg,x.cfg.ew0r,x.cfg.ew1r,Q,K⟩ x.e0r x.e1r:=⟨rfl,x.eb0r,x.eb1r,x.hvw3⟩
lemma c2_Ctx.rm1r(x:c2_Ctx):c2_RMatch x ⟨x.cfg,x.cfg.ew1r,x.cfg.ew0r,Q,K⟩ x.e1r x.e0r:=⟨rfl,x.eb1r,x.eb0r,FX x.hvw3⟩
def AZ(x:c2_Ctx)(a:ℕ):ℕ := (if a % 8=0 then x.w1 else a % 8)+8*(if a / 8 % 8=0 then x.w3 else a / 8 % 8)+64*x.q1+1024*x.q3
def AJ(x:c2_Ctx):ℕ := AZ x 0
def In(x:c2_Ctx)(a:ℕ):Prop:=(a / 64 % 16=0\/a / 64 % 16=x.q1)/\(a / 1024=0\/a / 1024=x.q3)/\a<16384
def Ao(x:c2_Ctx)(f:JN):Prop:=∀t fM wq,Ce t fM x.c->In x wq->f t fM wq=Q->f x.c (AF x.c) (AZ x wq)=Q
lemma Je{a:L}{w:ℕ}{g:ℕ->L}(c:Gv a w)(h:((bif a then Q else g 1)&&g 2&&g 3&&(bif a then Q else g 4))=Q):w<8/\g w=Q:=by{simp only[and_eq_true]at h;obtain⟨rfl,b⟩|rfl|rfl|⟨rfl,b⟩:=c<;>simp_all}
lemma GG{b a:L}{q:ℕ}{g:ℕ->L}(e:Da b a q)(h:((bif b then Q else g 1)&&g 2&&g 3&&(bif b then Q else g 4)&&g 5&&(bif a then Q else g 6)&&(bif a then Q else g 7)&&g 8&&g 9&&(bif a then Q else g 10))=Q):q<16/\g q=Q:=by{simp only[and_eq_true]at h;obtain⟨rfl,c⟩|rfl|rfl|⟨rfl,c⟩|rfl|⟨rfl,c⟩|⟨rfl,c⟩|rfl|rfl|⟨rfl,c⟩:=e<;>simp_all}
lemma K2(x:c2_Ctx)(a:L):(bif a then AJ x / 8 % 8 else AJ x % 8)=x.w a:=by{have c:=x.hw_b K;have b:=x.hw_b Q;simp only[c2_Ctx.w,UV,↓reduceIte]at c b;cases a<;>simp only[AJ,AZ,c2_Ctx.w,Vs,Vt,UV,↓reduceIte]<;>omega}
lemma IS{x:c2_Ctx}{b:ℕ}{a:L}{k:BK ℕ}:wQ x.cfg x.c (AF x.c) (AZ x b) a k=k x.c (AF x.c) (AZ x b) (x.q a):=by{have g:=x.hq_b K;have h:=x.hq_b Q;have f:=x.hw_b K;have e:=x.hw_b Q;simp only[c2_Ctx.q,c2_Ctx.w,UV,↓reduceIte]at g h f e;(dsimp only[wQ,c2_Ctx.q];cases a<;>simp only[Vs,Vt,UV,↓reduceIte,Fx,EQ]);({(rw[show AZ x b / 64 % 16=x.q1 by simp only[AZ];split_ifs<;>omega]);cases i:x.q1 with|zero=>omega | succ _=>rfl});{(rw[show AZ x b / 1024=x.q3 by simp only[AZ];split_ifs<;>omega]);cases i:x.q3 with|zero=>omega | succ _=>rfl}}
lemma Ez{x:c2_Ctx}{is3:L}{k:BK ℕ}(a:x.w is3≠0):wW x.cfg x.c (AF x.c) (AJ x) is3 k=k x.c (AF x.c) (AJ x) (x.w is3):=by{dsimp only[wW];rw[Fx,EQ,EQ,K2];cases b:x.w is3 with|zero=>exact Vx b a | succ _=>rfl}
section
variable {x : c2_Ctx}
@[local simp] lemma CI{b:L}:Ao x λ_ _ _=>b:=λ_ _ _ _ _ h=>h
@[local simp] lemma Hu:Ao x λt f _=>Bs x.cfg t f:=λ_ _ _ a _ h=>Vx h (by simp[DJ x a])
@[local simp] lemma MZ{f g:JN}(i:Ao x f)(e:Ao x g):Ao x λt a w=>f t a w&&g t a w:=by{intro t a w b c h;simp only[and_eq_true]at h ⊢;exact⟨i t a w b c h.1,e t a w b c h.2⟩}
@[local simp] lemma MP{f g:JN}(i:Ao x f)(e:Ao x g):Ao x λt a w=>f t a w||g t a w:=by{intro t a w b c h;simp only[or_eq_true]at h ⊢;exact h.imp (i t a w b c) (e t a w b c)}
@[local simp] lemma AE{b:L}{f g:JN}(e:Ao x f)(c:Ao x g) :
 Ao x λt a w=>bif b then f t a w else g t a w:=by cases b;exact c;exact e
@[local simp] lemma MY{f g:JN}(c:Ao x g):Ao x λt a w=>bif Bs x.cfg t a then f t a w else g t a w:=by{intro t a w b e h;dsimp only at h ⊢;rw[DJ x b]at h;rw[Co x];exact c t a w b e h}
@[local simp] lemma Ls{b:L}{f g:JN}(j:Ao x f)(i:Ao x g):Ao x λt a w=>bif b||Bs x.cfg t a then f t a w else g t a w:=by{intro t a w c e h;dsimp only at h ⊢;rw[DJ x c]at h;rw[Co x];cases b;exact i t a w c e h;exact j t a w c e h}
lemma K3{b:L}{f g:JN}(m:Ao x f)(n:Ao x g):Ao x λt c a=>bif !beq (bif b then mod (div a 8) 8 else mod a 8) 0 then f t c a else f t c a&&g t c a:=by{intro t c a e l h;have j:=x.hw_b K;have k:=x.hw_b Q;simp only[c2_Ctx.w,UV,↓reduceIte]at j k;dsimp only at h ⊢;simp only[EQ,Fx,BJ]at h ⊢;by_cases i:(bif b then a / 8 % 8 else a % 8)=0;({simp only[i,beq_self_eq_true,UW,Vs,and_eq_true]at h;have hf':=m t c a e l h.1;have hg':=n t c a e l h.2;cases(!(bif b then AZ x a / 8 % 8 else AZ x a % 8)==0)<;>simp[hf',hg']});{(have hc':(bif b then AZ x a / 8 % 8 else AZ x a % 8)≠0:=by{cases b<;>simp only[AZ,Vs,Vt]at i ⊢<;>split_ifs<;>omega});simp only[beq_eq_false_iff_ne.mpr i,beq_eq_false_iff_ne.mpr hc',UX,Vt]at h ⊢;exact m t c a e l h}}
@[local simp] lemma A5{p:ℕ}{k:BK L}(c:B5 p)(e:∀b,Ao x (k · · · b)):Ao x (AC · · · p k):=by{intro t j w a g h;dsimp only at h ⊢;obtain⟨i,f,rfl⟩:=c;rw[GF f];exact KY a ⟨i,rfl,rfl⟩ h λt' f' hm' h'=>e _ t' f' w hm' g h'}
@[local simp] lemma Io{a:L}{k:BK ℕ}(S:∀v,Ao x (k · · · v)):Ao x (wW x.cfg · · · a k):=by{intro t q b R V h;have A:=x.hw_b K;have G:=x.hw_b Q;simp only[c2_Ctx.w,UV,↓reduceIte]at A G;obtain⟨O,U,P⟩:=V;dsimp only[wW]at h ⊢;simp only[Fx,EQ,Bm,KZ]at h ⊢;(have o:∀v<8,v≠0->(bif a then b / 8 % 8 else b % 8)=0->In x (b+v*(bif a then 8 else 1))/\(x.w a=0->AZ x (b+v*(bif a then 8 else 1))=AZ x b+v*(bif a then 8 else 1))/\(v=x.w a->AZ x (b+v*(bif a then 8 else 1))=AZ x b):=λv s r f=>by{cases a<;>simp only[Vs,Vt,c2_Ctx.w,UV,↓reduceIte]at f ⊢ <;> exact⟨⟨by omega,by omega,by omega⟩,λe=>by simp only[AZ,e];split_ifs<;>omega,λe=>by subst e;simp only[AZ];split_ifs<;>omega⟩});cases f:(bif a then b / 8 % 8 else b % 8)with| zero=>{rw[f]at h;by_cases e:x.w a=0;({(rw[show(bif a then AZ x b / 8 % 8 else AZ x b % 8)=0 by{cases a<;>simp only[AZ,c2_Ctx.w,Vs,Vt,UV,↓reduceIte]at f e ⊢<;>split_ifs<;>omega}]);simp only[and_eq_true]at h ⊢;have m:∀v<8,v≠0->k t q (b+v*(bif a then 8 else 1)) v=Q->k x.c (AF x.c) (AZ x b+v*(bif a then 8 else 1)) v=Q:=λv s r hv'=>by{have⟨l,j,_⟩:=o v s r f;rw[<-j e];exact S v t q _ R l hv'};(cases z:(bif a then(bif x.cfg.ts then x.cfg.noW0 else x.cfg.noW1)else x.cfg.noW0)<;>simp only[z,Vs,Vt]at h ⊢);{exact⟨⟨⟨m 1 (by omega) (by omega) h.1.1.1,m 2 (by omega) (by omega) h.1.1.2⟩,m 3 (by omega) (by omega) h.1.2⟩,m 4 (by omega) (by omega) h.2⟩};{exact⟨⟨⟨trivial,m 2 (by omega) (by omega) h.1.1.2⟩,m 3 (by omega) (by omega) h.1.2⟩,trivial⟩}});{(rw[show(bif a then AZ x b / 8 % 8 else AZ x b % 8)=x.w a by{cases a<;>simp only[AZ,c2_Ctx.w,Vs,Vt,UV,↓reduceIte]at f ⊢<;>split_ifs<;>omega}]);have y:Gv (bif a then(bif x.cfg.ts then x.cfg.noW0 else x.cfg.noW1)else x.cfg.noW0) (x.w a):=by{cases a;exact DI x.hvw1 e;simp only[Aw];exact DI x.hvw3 e};have⟨s,h'⟩:=Je (g:=λv=>k t q (b+v*(bif a then 8 else 1)) v) y h;have⟨l,_,j⟩:=o (x.w a) s e f;have i:=S (x.w a) t q _ R l h';rw[j rfl]at i;cases n:x.w a with|zero=>exact Vx n e | succ _=>simpa[n]using i}} | succ v=>{rw[f]at h;(rw[show(bif a then AZ x b / 8 % 8 else AZ x b % 8)=v+1 by{cases a<;>simp only[AZ,Vs,Vt]at f ⊢<;>split_ifs<;>omega}]);exact S (v+1) t q b R ⟨O,U,P⟩ h}}
@[local simp] lemma M0{α : Type}{b:L}{k:BK α}{g c i e h:α}(j:∀a,Ao x (k · · · a)) :
 Ao x (wW x.cfg · · · b λt f w v=>match v with|1=>k t f w g | 2=>k t f w c | 3=>k t f w i | 4=>k t f w e | _=>k t f w h) :=
 Io λ_=>by split<;>exact j _
@[local simp] lemma MQ{b:L}{k:BK ℕ}(m:∀v,Ao x (k · · · v)) :
 Ao x (wQ x.cfg · · · b k):=by
 intro t c a l o h;dsimp only at h ⊢;rw[IS]
 have hvq:=x.hvq b;have n:=x.hq_b b;obtain⟨i,j,f⟩:=o
 dsimp only[wQ,c2_Ctx.q]at h hvq n ⊢;simp only[Fx,EQ,Bm,KZ]at h
 cases b<;>simp only[Vs,Vt,UV,↓reduceIte]at h hvq n ⊢
 . cases e:a / 64 % 16 with
   | zero=>rw[e]at h;have⟨_,h'⟩:=GG (g:=λv=>k t c (a+v*64) v) hvq h
           rw[show AZ x a=AZ x (a+x.q1*64)by simp only[AZ];split_ifs<;>omega]
           exact m x.q1 t c _ l ⟨Ae (by omega),by omega,by omega⟩ h'
   | succ v=>rw[e]at h;rw[show x.q1=v+1 by omega];exact m _ t c a l ⟨i,j,f⟩ h
 . cases e:a / 1024 with
   | zero=>rw[e,Aw x.cfg.ts x.cfg.noW1,Aw x.cfg.ts x.cfg.noW0]at h
           have⟨_,h'⟩:=GG (g:=λv=>k t c (a+v*1024) v) hvq h
           rw[show AZ x a=AZ x (a+x.q3*1024)by simp only[AZ];split_ifs<;>omega]
           exact m x.q3 t c _ l ⟨by omega,Ae (by omega),by omega⟩ h'
   | succ v=>rw[e]at h;rw[show x.q3=v+1 by omega];exact m _ t c a l ⟨i,j,f⟩ h
@[local simp] lemma JO{r:RdC}{k:ℕ->ℕ->ℕ->ℕ->L->L}(a:r.cfg=x.cfg)(b:∀q h,Ao x (k · · · q h)) :
 Ao x (r.qEff · · · k):=by unfold RdC.qEff;rw[a];simp (maxDischargeDepth:=25) [b]
@[local simp] lemma I9{r:RdC}{b:ℕ}{k:BK VN}(a:c2_RdOk x r)(c:∀q,Ao x (k · · · q)) :
 Ao x (HZ r b · · · k):=by rcases a.h0;rcases a.h1;unfold HZ;rw[a.hcfg];simp (maxDischargeDepth:=25) [*]
@[local simp] lemma L2{r:RdC}{i g l e:ℕ}{j f:L}{k:BK VM}(h:c2_RdOk x r)(m:∀p,Ao x (k · · · p)):Ao x (DY r i g j l e f · · · k):=by{rcases h.h0;rcases h.h1;unfold DY;extract_lets fin;have n:∀a b c d,Ao x (fin · · · a b c d):=λ_ _ _ _=>by{dsimp only[fin];simp (maxDischargeDepth:=25) [*]};simp (maxDischargeDepth:=25) [*];split<;>simp (maxDischargeDepth:=25) [*]}
@[local simp] lemma L3{r:RdC}{k:BK L}(a:c2_EW27 r.w1)(c:∀b,Ao x (k · · · b)) :
 Ao x (EP r · · · k):=by rcases a;unfold EP;simp (maxDischargeDepth:=25) [*]
@[local simp] lemma Mz{r:RdC}{X c1:ℕ}{q s:L}{k:BK VM}(o:c2_RdOk x r)(a:∀p,Ao x (k · · · p)):Ao x (Fr r X c1 q s · · · k):=by{have hcfg:=o.hcfg;obtain⟨g,S,n,t,A,V,m,f,h,l,U,O⟩:=o.h0;obtain⟨j,y,i,R,e,G,v,P,w,c,z,b⟩:=o.h1;(unfold Fr;extract_lets ap;have Y:Ao x ap:=by{dsimp only[ap];refine A5 g λ_=>AE (a _) <| A5 n λ_=>AE (a _) <| A5 f λ_=>A5 h λ_=>AE (a _) <| I9 o λ_=>AE (a _) ?_;refine AE ?_ <| AE ?_ <| A5 b λ_=>AE ?_ <| A5 c λ_=>?_;all_goals {refine AE (a _) <| AE (by simp (maxDischargeDepth:=25) [*]) <| A5 b λ_=>AE (a _) <| A5 c λ_=>AE (a _) <| A5 e λ_=>?_;refine AE (by simp (maxDischargeDepth:=25) [*]) <| A5 j λ_=>AE (a _) <| A5 i λ_=>AE (by simp (maxDischargeDepth:=25) [*]) <| A5 m λ_=>AE (a _) <| A5 l λ_=>AE (a _) (by simp (maxDischargeDepth:=25) [*])}});simp (maxDischargeDepth:=15) [*]}
@[local simp] lemma MA{r:RdC}{Y o:ℕ}{q s:L}{k:BK VM}(l:c2_RdOk x r)(b:∀p,Ao x (k · · · p)):Ao x (Fs r Y o q s · · · k):=by{have hcfg:=l.hcfg;have aa:=l.h1;obtain⟨f,n,c,w,A,X,S,e,g,P,U,O⟩:=l.h0;obtain⟨m,i,a,R,v,G,y,j,h,V,z,t⟩:=l.h1;unfold Fs;refine A5 f λ_=>A5 m λ_=>AE ?_ ?_;{refine AE (b _) <| A5 a λ_=>AE (b _) <| A5 c λ_=>AE (b _) <| A5 i λ_=>?_;extract_lets o;have ac:Ao x o:=by{dsimp only[o];simp (maxDischargeDepth:=25) [*]};simp (maxDischargeDepth:=15) [*]};{refine A5 c λ_=>AE (b _) <| A5 a λ_=>AE (b _) <| AE (by simp (maxDischargeDepth:=20) [*]) <| AE (by simp (maxDischargeDepth:=15) [*]) <| AE (by simp (maxDischargeDepth:=15) [*]) <| A5 e λ_=>A5 g λ_=>AE (b _) ?_;extract_lets gm;(have ab:Ao x gm:=by{dsimp (config:={ zeta:=K,zetaDelta:=Q }) only[gm];refine I9 l λ_=>AE (b _) <| A5 h λ_=>AE (b _) ?_;refine AE ?_ <| AE ?_ <| AE ?_ <| A5 j λ_=>?_;all_goals simp (maxDischargeDepth:=25) [*]});refine AE (by simp (maxDischargeDepth:=15) [*]) <| A5 n λ_=>?_;simp (config:={ zetaDelta:=Q }) (maxDischargeDepth:=25) [*]}}
@[local simp] lemma FY{r:RdC}{e c a b:L}{g f:ℕ}{k:BK VM}(h:c2_RdOk x r)(i:∀p,Ao x (k · · · p)):Ao x (Ej r e g c f a b · · · k):=by{rcases h.h1;cases e<;>cases c<;>unfold Ej<;>simp (maxDischargeDepth:=25) [*]}
@[local simp] lemma MB{r:RdC}{b a:ℕ}{e:L}{k:BK VL}(c:c2_RdOk x r)(g:∀s,Ao x (k · · · s)):Ao x (CY r b a e · · · k):=by{rcases c.h0;rcases c.h1;unfold CY;rw[c.hcfg];extract_lets gw;(have f:Ao x gw:=by{dsimp only[gw];refine AE ?_ (K3 ?_ ?_)<;>simp (maxDischargeDepth:=25) [*]});simp (maxDischargeDepth:=25) [*]}
@[local simp] lemma FN{r:RdC}{a:L}{b:ℕ}{k:BK VL}(c:c2_RdOk x r)(e:∀s,Ao x (k · · · s)) :
 Ao x (FW r a b · · · k):=by rcases c.h0;unfold FW;simp (maxDischargeDepth:=25) [*]
@[local simp] lemma Ha{r:RdC}{a:L}{b:ℕ}{k:BK VL}(c:c2_RdOk x r)(e:∀s,Ao x (k · · · s)) :
 Ao x (Ex r a b · · · k):=by rcases c.h0;unfold Ex;simp (maxDischargeDepth:=25) [*]
@[local simp] lemma K4{w:EW}{c:L}{k:BK L}(a:c2_EW27 w)(e:∀b,Ao x (k · · · b)) :
 Ao x (IQ · · · w c k):=by rcases a;unfold IQ;simp (maxDischargeDepth:=25) [*]
@[local simp] lemma K5{w:EW}{c:L}{k:BK L}(a:c2_EW27 w)(e:∀b,Ao x (k · · · b)) :
 Ao x (IR · · · w c k):=by rcases a;unfold IR;simp (maxDischargeDepth:=25) [*]
@[local simp] lemma Kr{w:EW}{f e a:L}{b:BK (Ug ℕ)}(c:c2_EW27 w)(g:∀o,Ao x (b · · · o)) :
 Ao x (L1 · · · w f e a b):=by rcases c;unfold L1;simp (maxDischargeDepth:=25) [*]
@[local simp] lemma Fa{p1 p3 a b c d d13 limN m4 svp s1 s3 cP wO tlo k}(e:c2_EW27 wO)(f:∀o,Ao x (k · · · o)):Ao x (FK x.cfg p1 p3 a b c d d13 limN m4 svp s1 s3 cP wO tlo · · · k):=by{unfold FK;refine AE (f _) (Kr e λo=>by cases o<;>simp (maxDischargeDepth:=25) [*])}
@[local simp] lemma MU{p1 p3 a b c d d13 limP m4 svp s1 s3 k}(e:∀o,Ao x (k · · · o)):Ao x (Ht x.cfg p1 p3 a b c d d13 limP m4 svp s1 s3 · · · k):=by{unfold Ht;refine AE (e _) (Kr By λo=>by cases o<;>simp (maxDischargeDepth:=25) [*])}
@[local simp] lemma MC{rf rr p1 p3 cqr c0r d13 ra1 svp}(s:rf.cfg=x.cfg)(q:rr.cfg=x.cfg):Ao x (DN x.cfg rf rr p1 p3 cqr c0r d13 ra1 svp):=by{have h:c2_RdOk x ⟨x.cfg,ew0,ew1,K,K⟩:=⟨rfl,Bt,By⟩;have g:c2_RdOk x ⟨x.cfg,ew1,ew0,K,K⟩:=⟨rfl,By,Bt⟩;have j:c2_RdOk x ⟨x.cfg,x.cfg.ew0r,x.cfg.ew1r,Q,K⟩:=⟨rfl,BN Bt x.ts x.tl0,BN By x.ts x.tl1⟩;have l:c2_RdOk x ⟨x.cfg,x.cfg.ew1r,x.cfg.ew0r,Q,K⟩:=⟨rfl,BN By x.ts x.tl1,BN Bt x.ts x.tl0⟩;have m:∀a b c d m4,Ao x (DH x.cfg p1 p3 a b c d c0r d13 (add 12 (CP x.cfg.c1 4)) ra1 svp · · · m4):=λ_ _ _ _ _=>by{unfold DH;exact Ls CI <| FN g λ_=>FN l λ_ => Fa Bt λ_=>AE CI <| Ha g λ_ => Fa Bt λ_=>AE CI <| A5 (I8 Bt ..) λ_=>AE Hu <| FN j λ_=>Ha h λ_=>Fa By λ_=>AE CI <| FN h λ_=>Fa By λ_=>MP CI Hu};(have f:c2_EW27 (bif(match x.cfg.mode with|.m7=>Q | _=>K)then ew1 else ew0):=by{cases x.cfg.mode<;>simp});have i:=f.b21;have o:∀{k:BK ℕ},(∀v,Ao x (k · · · v))->Ao x (Gq x.cfg p1 · · · k):=λe=>by{unfold Gq;exact AE (e _) (Io λ_=>e _)};have w:∀{k:BK ℕ},(∀v,Ao x (k · · · v))->Ao x (Ft rf p1 · · · k):=λe=>by{unfold Ft;exact AE (e _) (JO s λ_ _=>e _)};have t:∀{k:BK ℕ},(∀v,Ao x (k · · · v))->Ao x (Fu x.cfg rr p3 · · · k):=λe=>by{unfold Fu;exact AE (e _) (JO q λ_ _=>e _)};have r:∀{k:BK ℕ},(∀v,Ao x (k · · · v))->Ao x (E8 x.cfg p3 · · · k):=λe=>by{unfold E8;exact AE (e _) (AE (Io λ_=>e _) (e _))};have n:∀{hi}{k:BK ℕ},(∀v,Ao x (k · · · v))->Ao x (Fv x.cfg hi cqr · · · k):=λe=>by{unfold Fv;exact AE (MQ λ_=>AE (A5 Gw λ_=>e _) (e _)) (e _)};unfold DN;exact o λ_=>w λ_=>t λ_=>r λ_=>AE CI <| n λ_ => K5 f λ_=>K4 f λ_=>AE (A5 i λ_=>m _ _ _ _ _) (m _ _ _ _ _)}
@[local simp] lemma Jf{rf rr p1 p3 cqr c0r d13 ra0 ra1 svp}(g:rf.cfg=x.cfg)(f:rr.cfg=x.cfg):Ao x (CZ x.cfg rf rr p1 p3 cqr c0r d13 ra0 ra1 svp):=by{have e:c2_RdOk x ⟨x.cfg,ew0,ew1,K,K⟩:=⟨rfl,Bt,By⟩;have c:c2_RdOk x ⟨x.cfg,x.cfg.ew0r,x.cfg.ew1r,Q,K⟩:=⟨rfl,BN Bt x.ts x.tl0,BN By x.ts x.tl1⟩;(have a:c2_EW27 (bif(match x.cfg.mode with|.m6=>Q | _=>K)then ew0 else ew1):=by{cases x.cfg.mode<;>simp});have b:=a.b03;unfold CZ EX Gr H0 Gs;simp (maxDischargeDepth:=40) [*]}
lemma JP:Ao x (Gd x.cfg):=by{unfold Gd;extract_lets rr ra0 ra1 runP3;(have g:c2_RdOk x rr:=by{dsimp only[rr];cases x.cfg.ts<;>first|exact⟨rfl,BN By x.ts x.tl1,BN Bt x.ts x.tl0⟩|exact⟨rfl,BN Bt x.ts x.tl0,BN By x.ts x.tl1⟩});have f:∀a b k,(∀p,Ao x (k · · · p))->Ao x (runP3 a b · · · k):=λ_ _ _ h=>AE (FY g h) (FY g h);refine f K K _ λe=>AE CI ?_;unfold Jp;refine AE (Io λ_=>?_) ?_;all_goals {refine FY ⟨rfl,Bt,By⟩ λi=>AE CI ?_;extract_lets goP3;have c:∀p3,Ao x (goP3 · · · p3):=λ_=>by{dsimp only[goP3];exact AE CI (AE Hu (AE Hu (Jf rfl g.hcfg)))};exact AE (f Q (!i.freeOpp) _ c) (c e)}}
end
section
variable {x : c2_Ctx}
lemma Hb{r:RdC}{k:ℕ->ℕ->ℕ->ℕ->L->L}(a:r.cfg=x.cfg):r.qEff x.c (AF x.c) (AJ x) k=k x.c (AF x.c) (AJ x) (x.qe r).1 (x.qe r).2:=by{unfold RdC.qEff;rw[a,AJ,IS];have b:DO x JM x.qrev:=λ_ _=>DZ Gw ⟨26,rfl,As _ 27 26 (by omega)⟩;have e:DO x (bif r.is3 then MN else MM) (x.qh r.is3):=λ_ _=>by{cases r.is3;{exact DZ K0 ⟨24,rfl,As _ 27 24 (by omega)⟩};{exact DZ K1 ⟨25,rfl,As _ 27 25 (by omega)⟩}};simp only[c2_Ctx.qe,BX,BJ,b,Aw];grind}
lemma Ip{r:RdC}{b:At}{k:BK L}(a:c2_EWBit x r.w1 b):EP r x.c (AF x.c) (AJ x) k=k x.c (AF x.c) (AJ x) (Al b):=by{rcases a;unfold EP Al;simp only[*,Aw];grind}
lemma Iq{w:EW}{e:At}{a:L}{k:BK L}(b:c2_EWBit x w e):IQ x.c (AF x.c) (AJ x) w a k=k x.c (AF x.c) (AJ x) (Cc e a):=by{rcases b;unfold IQ Cc;simp only[*,Aw];grind}
lemma Ir{w:EW}{e:At}{a:L}{k:BK L}(b:c2_EWBit x w e):IR x.c (AF x.c) (AJ x) w a k=k x.c (AF x.c) (AJ x) (Cd e a):=by{rcases b;unfold IR Cd;simp only[*,Aw];grind}
lemma JQ{w:EW}{e:At}{b g a:L}{f:BK (Ug ℕ)}(h:c2_EWBit x w e):L1 x.c (AF x.c) (AJ x) w b g a f=f x.c (AF x.c) (AJ x) (EF e b g a):=by{rcases h;unfold L1 EF;cases b<;>(simp only[*,G7,Aw,UV,↓reduceIte];grind)}
lemma FO{r:RdC}{l i:At}{j a m b:ℕ}{g e:L}{k:BK VM}(h:c2_EWBit x r.w0 l)(f:c2_EWBit x r.w1 i):DY r j a g m b e x.c (AF x.c) (AJ x) k=k x.c (AF x.c) (AJ x) (AR l i j a g m b e):=by{rcases h;rcases f;unfold DY AR;cases g<;>obtain _|_|_|_|_|_:=a<;>(simp only[*,G7,BJ,Bm,Aw,UV,↓reduceIte];grind)}
lemma Gx{is3 c:L}{b:ℕ}{k:BK ℕ}(e:b≠0->x.w is3≠0):(bif beq b 0 then k x.c (AF x.c) (AJ x) 0 else bif c then wW x.cfg x.c (AF x.c) (AJ x) is3 λt f w v=>k t f w (bif beq v 4 then 0 else 1)else k x.c (AF x.c) (AJ x) 1)=k x.c (AF x.c) (AJ x) (if b=0 then 0 else if c&&(x.w is3==4)then 0 else 1):=by{by_cases a:b=0;{simp[a]};{simp only[a,beq_eq_false_iff_ne.mpr a,BJ,Vs,↓reduceIte];cases c;simp;simp only[U0,Ez (e a),Aw,↓reduceIte]}}
lemma J4{a:ℕ}{k:BK ℕ}(b:a≠0->x.w1≠0):(bif beq a 0 then k x.c (AF x.c) (AJ x) 0 else wW x.cfg x.c (AF x.c) (AJ x) K λt f w v=>k t f w (bif beq v 4 then 0 else 1))=k x.c (AF x.c) (AJ x) (if a=0 then 0 else if x.w1==4 then 0 else 1):=by{have:=Gx (x:=x) (is3:=K) (c:=Q) (k:=k) b;simpa[c2_Ctx.w]using this}
lemma FP{r:RdC}{b:ℕ}{e:ℕ->L->L}{k:BK ℕ}(a:r.cfg=x.cfg):(bif beq b 0 then k x.c (AF x.c) (AJ x) 0 else r.qEff x.c (AF x.c) (AJ x) λt f w q g=>k t f w (bif e q g then 0 else 1))=k x.c (AF x.c) (AJ x) (if b=0 then 0 else if e (x.qe r).1 (x.qe r).2 then 0 else 1):=by{rw[Hb a];by_cases h:b=0<;>simp[h,Aw]}
lemma IT{p1 k}(h:p1.twQs≠0->x.w1≠0):Gq x.cfg p1 x.c (AF x.c) (AJ x) k=k x.c (AF x.c) (AJ x) (if p1.twQs=0 then 0 else if x.w1==4 then 0 else 1):=J4 h
lemma H1{p3 k}(h:p3.twQs≠0->x.w3≠0):E8 x.cfg p3 x.c (AF x.c) (AJ x) k=k x.c (AF x.c) (AJ x) (if p3.twQs=0 then 0 else if x.ts&&(x.w3==4)then 0 else 1):=Gx (is3:=Q) (c:=x.cfg.ts) h
lemma IU{p3 k}(h:p3.twQs≠0->x.w3≠0):H0 x.cfg p3 x.c (AF x.c) (AJ x) k=k x.c (AF x.c) (AJ x) (if p3.twQs=0 then 0 else if !x.ts&&(x.w3==4)then 0 else 1):=Gx (is3:=Q) (c:=!x.cfg.ts) h
lemma IV{r p1 k}(a:r.cfg=x.cfg) :
 Ft r p1 x.c (AF x.c) (AJ x) k=k x.c (AF x.c) (AJ x) (if p1.tw10=0 then 0 else if(x.qe r).1=10 then 0 else 1):=by unfold Ft;rw[FP a];simp
lemma IW{r p3 k}(a:r.cfg=x.cfg):Fu x.cfg r p3 x.c (AF x.c) (AJ x) k=k x.c (AF x.c) (AJ x) (if p3.tw10=0 then 0 else if(!x.ts/\(((x.qe r).1=2/\(x.qe r).2=K)\/(x.qe r).1=4))\/(x.ts/\(x.qe r).1=10)then 0 else 1):=by{unfold Fu;rw[FP a];congr 1;simp only[BJ,c2_Ctx.cfg,Ew];grind}
lemma IX{r p1 k}(a:r.cfg=x.cfg):Gr r p1 x.c (AF x.c) (AJ x) k=k x.c (AF x.c) (AJ x) (if p1.tw10=0 then 0 else if((x.qe r).1=2/\(x.qe r).2=K)\/(x.qe r).1=4 then 0 else 1):=by{unfold Gr;rw[FP a];congr 1;simp only[BJ];grind}
lemma IY{r p3 k}(a:r.cfg=x.cfg):Gs x.cfg r p3 x.c (AF x.c) (AJ x) k=k x.c (AF x.c) (AJ x) (if p3.tw10=0 then 0 else if(x.ts/\(((x.qe r).1=2/\(x.qe r).2=K)\/(x.qe r).1=4))\/(!x.ts/\(x.qe r).1=10)then 0 else 1):=by{unfold Gs;rw[FP a];congr 1;simp only[BJ,c2_Ctx.cfg,Ew];grind}
lemma Is{r:RdC}{a i:At}{m:ℕ}{k:BK VN}(b:c2_RMatch x r a i)(j:F a 0 1=K)(l:F a 0 3=K):HZ r m x.c (AF x.c) (AJ x) k=k x.c (AF x.c) (AJ x) (A6 a i m (x.w r.is3)):=by{rcases b.h0;rcases b.h1;unfold HZ A6;rw[b.hcfg];simp only[*];by_cases f:Al i=Q;{unfold Al at f;simp only[Aw];grind};{have hf1':Al i=K:=UT.mpr f;by_cases e:F a 0 2=Q;{simp[e]};{have h02':F a 0 2=K:=UT.mpr e;(have g:x.w r.is3≠0:=by{obtain⟨h,_⟩|h|h|⟨h,_⟩:=C9 b.hvw (by simp[Al,j,h02',l]) hf1'<;>omega});rw[Ez g];unfold Al at hf1';obtain⟨h,_⟩|h|h|⟨h,_⟩:=DI b.hvw g<;>(simp only[h02',h,BJ,Aw];grind)}}}
lemma IZ{r:RdC}{a e:At}{i o:ℕ}{f g:L}{k:BK VM}(b:c2_RMatch x r a e):Fr r i o f g x.c (AF x.c) (AJ x) k=k x.c (AF x.c) (AJ x) (Cp a i e o (x.w r.is3) (x.qe r).1 (x.qe r).2 f g):=by{rcases b.h0;rcases b.h1;unfold Fr Cp;simp only[*];(cases h:F a 0 1<;>cases j:F a 0 3);({simp only[Is b h j, *,Hb b.hcfg,FO b.h0 b.h1,Bm,BJ,Fw];unfold Bo;set q:=A6 a e i (x.w r.is3);(cases v:q.ok<;>cases t:q.l1<;>cases m:F a 2 1<;>cases n:F a 2 3<;>cases l:F e 3 2<;>cases s:F e 3 0);(all_goals simp only[UX,UW,U3,U0,U4,UZ,U2,Bool.or_true,Vs,Vt,UV,↓reduceIte]);all_goals ((try simp only[Aw]);grind (splits:=16))});all_goals (simp only[Aw];grind)}
lemma I0{r:RdC}{a e:At}{n A:ℕ}{i l:L}{k:BK VM}(b:c2_RMatch x r a e):Fs r n A i l x.c (AF x.c) (AJ x) k=k x.c (AF x.c) (AJ x) (Cq a n e A (x.w r.is3) (x.qe r).1 (x.qe r).2 i l):=by{rcases b.h0;rcases b.h1;unfold Fs Cq;simp only[*,Ip b.h1];(cases f:F a 0 1<;>cases g:F a 0 3<;>cases y:F e 0 3);({simp only[Is b f g, *,Hb b.hcfg,FO b.h0 b.h1,Bm,BJ,Fw];unfold BW Bz;set q:=A6 a e n (x.w r.is3);(have t:F a 0 2=K->Al e=K->x.w r.is3≠0:=λj m=>by{obtain⟨h,_⟩|h|h|⟨h,_⟩:=C9 b.hvw (by simp[Al,f,j,g]) m<;>omega});cases O:q.ok;{simp only[UX,U3,U0,U4,UZ,UV,↓reduceIte,Aw];grind (splits:=16)};{(cases G:q.l1<;>cases o:F a 2 1<;>cases v:F a 2 3<;>cases z:F e 2 3<;>cases s:F e 2 1);(all_goals simp only[UX,UW,U3,U0,U4,UZ,U2,Bool.or_true,Vs,Vt,UV,↓reduceIte]);all_goals ((try simp only[Aw]);grind (splits:=16))}});all_goals (simp only[Bm,Aw];grind (splits:=16))}
lemma Fy{r:RdC}{b e:At}{a0 a1 p21 ps1:L}{c0 c1:ℕ}{k:BK VM}(a:c2_RMatch x r b e):Ej r a0 c0 a1 c1 p21 ps1 x.c (AF x.c) (AJ x) k=k x.c (AF x.c) (AJ x) (AI b a0 c0 e a1 c1 (x.w r.is3) (x.qe r).1 (x.qe r).2 p21 ps1):=by{(cases a0<;>cases a1);rfl;{rcases a.h1;unfold Ej AI;simp only[*,Bm,Aw];grind};exact IZ a;exact I0 a}
lemma EI{r:RdC}{m l:At}{base a:ℕ}{cbn:L}{k:BK VL}(g:c2_RMatch x r m l)(o:cbn=K->Al m=K)(h:CY r base a cbn x.c (AF x.c) (AJ x) k=Q):k x.c (AF x.c) (AJ x) (B3 l base a (x.w r.is3))=Q:=by{rcases g.h0;rcases g.h1;unfold CY at h;rw[g.hcfg]at h;simp only[*]at h;unfold B3;by_cases j:Al l=Q;{unfold Al at j;simp only[Bm,Aw]at h ⊢;grind};{have hf1':Al l=K:=UT.mpr j;have b:(bif r.is3 then AJ x / 8 % 8 else AJ x % 8)=x.w r.is3:=K2 x r.is3;by_cases e:x.w r.is3=0;({(have f:Al m=Q:=by{obtain q|⟨_,h0|h1'⟩:=g.hvw;({obtain⟨h',_⟩|h'|h'|⟨h',_⟩:=q<;>omega});exact h0;{exact Vx h1' (by simp[hf1'])}});have i:cbn=Q:=by{cases n:cbn;exact Vx f (by simp[o n]);rfl};unfold Al at f hf1';simp only[i,EQ,Fx,b,e,BJ,Aw]at h ⊢;grind});{rw[Ez e]at h;obtain⟨hw',_⟩|hw'|hw'|⟨hw',_⟩:=DI g.hvw e <;> (unfold Al at hf1';simp only[EQ,Fx,b,hw',BJ,Bm,Aw]at h ⊢;grind)}}}
lemma Ff{r:RdC}{e l:At}{a:L}{b:ℕ}{k:BK VL}(m:c2_RMatch x r e l)(h:FW r a b x.c (AF x.c) (AJ x) k=Q):k x.c (AF x.c) (AJ x) (BI e a b (x.w r.is3) l)=Q:=by{rcases m.h0;unfold FW at h;simp only[*]at h;unfold BI;by_cases j:a=Q/\F e 0 1=K/\F e 0 3=K/\F e 0 2=K/\(F e 2 1=Q\/F e 2 3=Q);{obtain⟨n,f,g,i,o⟩:=j;have h2':(!F e 2 1&&!F e 2 3)=K:=by{grind};have h':=EI m (λ_=>by simp[Al,f,i,g]) (by simpa[n,f,g,i,h2']using h);simp only[Aw]at h' ⊢;grind};{simp only[Aw]at h ⊢;grind}}
lemma Gy{r:RdC}{i m:At}{a:L}{g:ℕ}{k:BK VL}(l:c2_RMatch x r i m)(h:Ex r a g x.c (AF x.c) (AJ x) k=Q):k x.c (AF x.c) (AJ x) (BF i a g (x.w r.is3) m)=Q:=by{rcases l.h0;unfold Ex at h;simp only[*]at h;unfold BF;cases a;({by_cases f:F i 0 2=K/\(F i 0 1=K\/F i 1 2=K);({have h':=EI (base:=0) (cbn:=Q) l (by simp) (by obtain⟨o,n|n⟩:=f<;>simp[o,n]at h ⊢<;>exact h);grind});{simp only[Aw]at h ⊢;grind}});{cases b:F i 0 3;swap;{simp only[b,Aw]at h ⊢;grind};cases e:F i 0 1;{by_cases f:F i 2 3=Q/\F i 0 2=K;{have h':=EI (base:=0) (cbn:=K) l (λ_=>by simp[Al,e,f.2,b]) (by simp only[b,e,f.1,f.2,UW,Vs]at h;exact h);simp only[Bm,Aw]at h' ⊢;grind};{simp only[b,e,Aw]at h ⊢;grind}};{cases j:F i 1 3;swap;{simp only[b,e,j,Aw]at h ⊢;grind};have h':=EI (base:=1) (cbn:=Q) l (by simp) (by simp only[b,e,j,UW,Vt,Vs]at h;exact h);grind}}}
end
lemma K6{c}(h:c=1\/c=2)(n:ℕ):CP c n=c*n:=by obtain rfl|rfl:=h<;>simp[CP];omega
lemma K7{a b}(e:a=1\/a=2)(c:b=1\/b=2):KX a b=min a b:=by obtain rfl|rfl:=e<;>obtain rfl|rfl:=c<;>rfl
lemma Hc{e lu lv n co}(h:EF e lu lv n=T co):co<=2:=by unfold EF at h;split_ifs at h<;>try (injection h with h;omega)
lemma Ja{c a s v k r:ℕ}(b:c=1\/c=2)(e:v<=s)(h:ble (add a (CP c (sub s v))) (add r (CP c k))=Q):(a:ℤ)+c*((s:ℤ)-v-k)<=r:=by{have l:=Gu.mp h;simp only[Bm,G8,K6 b]at l;zify [e]at l;linarith}
lemma Em{c a s v k r:ℕ}(b:c=1\/c=2)(e:v<=s)
 (h:ble (add (CP c (sub s v)) a) (add r (CP c k))=Q):(a:ℤ)+c*((s:ℤ)-v-k)<=r :=
 Ja b e (by simpa[VF]using h)
lemma Hv(p s b a:ℕ):add (bif p==s then 0 else bif !(p==0)then b else s) a=(if p=s then 0 else if p≠0 then b else s)+a:=by{by_cases c:p=s<;>by_cases e:p=0<;>simp[c,e,Aw]}
lemma JR(b:L):((bif b then 0 else 1:ℕ):ℤ)-1=if b then -1 else 0:=by cases b<;>decide
lemma Hd{base:ℕ}{a b e:L}(c:4<=base) :
 let m4:=if a then base+b.toNat-(!e).toNat else base+b.toNat
 3<=m4/\(m4:ℤ)-4=((base:ℤ)-4)+b.toNat-(if a&&!e then 1 else 0):=by cases a<;>cases e<;>simp<;>omega
lemma DP{e b:At}{a:L}{c w:ℕ}(h:w=0):(BI e a c w b).twQs=0:=by subst h;exact Il ..
lemma H2{e b:At}{a:L}{c w:ℕ}(h:w=0):(BF e a c w b).twQs=0:=by subst h;exact G9 ..
lemma It{b c o q e m4 l n a u v m1 s w x m:ℕ}{k:L->L}{t:ℤ}(i:b=1\/b=2)(j:c=1\/c=2)(G:3<=m4)(A:(m4:ℤ)-4=t)(y:a<=2)(O:v<=1)(z:m<=1)(h:(bif !ble (add (add o q) (CP b (sub (add (add (add (add m4 l) n) a) u) v))) (add 11 (CP b 5))then k K else k (ble (add (CP c (sub (sub (add (add (add (add m1 4) s) w) x) a) m)) e) (add 12 (CP c 4))))=Q):∃ok,(ok=Q->(o:ℤ)+q+b*(t+l+n+((a:ℤ)-1)+u-v)<=11/\(e:ℤ)+c*(((m1:ℤ)-1)-((a:ℤ)-1)+s+w+x-m)<=12)/\k ok=Q:=by{by_cases r:ble (add (add o q) (CP b (sub (add (add (add (add m4 l) n) a) u) v))) (add 11 (CP b 5))=Q;({simp only[r,UW,Vs]at h;refine⟨_,λf=>⟨?_,?_⟩,h⟩;({have g:=Ja i (by simp only[Bm];omega) r;simp only[Bm]at g;rw[<-A];push_cast at g ⊢;obtain rfl|rfl:=i<;>linarith});{rw[G8,G8,Nat.sub_sub]at f;have g:=Em j (by simp only[Bm];omega) f;simp only[Bm]at g;push_cast at g ⊢;obtain rfl|rfl:=j<;>linarith}});{simp only[UT.mpr r,UX,Vt]at h;exact⟨K,Uk,h⟩}}
section
variable {x : c2_Ctx}
lemma Gz{p1 p3 a b c' d cP s1 s3 wO eO tlo k}{m4:ℕ}{z:ℤ}(y:cP=1\/cP=2)(O:3<=m4)(U:(m4:ℤ)-4=z)(o:c2_EWBit x wO eO)(r:x.w1=0->s1.twQs=0)(S:x.w3=0->s3.twQs=0)(h:FK x.cfg p1 p3 a b c' d (p1.d+p3.d) (add 12 (CP x.cfg.c1 4)) m4 (xor x.cfg.ts p3.sh) s1 s3 cP wO tlo x.c (AF x.c) (AJ x) k=Q):∃ok,(ok=Q->C3 x.c1 cP x.ts tlo eO x.w1 x.w3 p1 p3 a b c' d z s1 s3)/\k x.c (AF x.c) (AJ x) ok=Q:=by{unfold FK at h;cases l:(!s1.ok||!s3.ok);swap;{simp only[l,Vt]at h;exact⟨K,Uk,h⟩};simp only[l,Vs]at h;simp only[Bool.or_eq_false_iff,Bool.not_eq_false']at l;rw[JQ o]at h;cases g:EF eO s1.ol (xor tlo s3.ol) Q with| none=>{rw[g]at h;exact⟨K,Uk,h⟩} | some w=>{rw[g]at h;dsimp only at h;have A:=Hc g;(have j:∀b:L,b.toNat<=1:=λb=>by{cases b<;>decide});have s:x.cfg.ts=x.ts:=rfl;have n:s1.twQs≠0->wW x.cfg x.c (AF x.c) (AJ x) K=λk=>k x.c (AF x.c) (AJ x) x.w1 := λq=>funext λ_=>Ez (is3:=K) (λt=>q (r t));have v:s3.twQs≠0->wW x.cfg x.c (AF x.c) (AJ x) Q=λk=>k x.c (AF x.c) (AJ x) x.w3 := λq=>funext λ_=>Ez (is3:=Q) (λt=>q (S t));(by_cases e:s1.twQs=0<;>by_cases f:s3.twQs=0<;>cases i:x.ts);all_goals {simp only[s,i,BJ]at h;(try simp only[e,beq_self_eq_true,Vt]at h);(try simp only[beq_eq_false_iff_ne.mpr e,Vs,n e]at h);(try simp only[f,beq_self_eq_true,Vt]at h);(try simp only[beq_eq_false_iff_ne.mpr f,Vs,v f]at h);obtain⟨ok,m,R⟩:=It (k:=k x.c (AF x.c) (AJ x)) y x.hc1 O U A (j _) (j _) h;exact⟨ok,λr=>let⟨P,G⟩:=m r;⟨l.1,l.2,w,g,A,by simpa[e,f,i,Aw]using P,by rw[Hv,Hv,JR]at G;simpa[e,f]using G⟩,R⟩}}}
lemma JS{p1 p3 a b c' d s1 s3 k}{m4:ℕ}{q:ℤ}(w:3<=m4)(O:(m4:ℤ)-4=q)(G:x.w3=0->s3.twQs=0)(h:Ht x.cfg p1 p3 a b c' d (p1.d+p3.d) (add 12 (CP x.cfg.c0 4)) m4 (xor x.cfg.ts p3.sh) s1 s3 x.c (AF x.c) (AJ x) k=Q):∃ok,(ok=Q->Fe x.c0 x.ts x.tl1 x.e1 x.w3 p1 p3 a b c' d q s1 s3)/\k x.c (AF x.c) (AJ x) ok=Q:=by{unfold Ht at h;cases j:(!s1.ok||!s3.ok);swap;{simp only[j,Vt]at h;exact⟨K,Uk,h⟩};simp only[j,Vs]at h;simp only[Bool.or_eq_false_iff,Bool.not_eq_false']at j;rw[JQ x.eb1,show x.cfg.tl1=x.tl1 from rfl]at h;cases f:EF x.e1 s1.ol (xor x.tl1 s3.ol) K with| none=>{rw[f]at h;exact⟨K,Uk,h⟩} | some o=>{rw[f]at h;dsimp only at h;have r:=Hc f;(have i:∀b:L,b.toNat<=1:=λb=>by{cases b<;>decide});have m:x.cfg.ts=x.ts:=rfl;have n:s3.twQs≠0->wW x.cfg x.c (AF x.c) (AJ x) Q=λk=>k x.c (AF x.c) (AJ x) x.w3 := λt=>funext λ_=>Ez (is3:=Q) (λz=>t (G z));(by_cases e:s3.twQs=0<;>cases g:x.ts);all_goals {simp only[m,g,BJ]at h;(try simp only[e,beq_self_eq_true,Vt]at h);(try simp only[beq_eq_false_iff_ne.mpr e,UX,UW,Vs,Vt,n e]at h);obtain⟨ok,l,A⟩:=It (k:=k x.c (AF x.c) (AJ x)) x.hc0 x.hc0 w O r (i _) (i _) h;exact⟨ok,λv=>let⟨y,s⟩:=l v;⟨j.1,j.2,o,f,r,by simpa[e,g,Aw]using y,by rw[Hv,Hv,JR]at s;simpa[e]using s⟩,A⟩}}}
end
lemma K8(e c:ℕ)(b a:L):(bif beq e 1&&b then bif beq c 5||beq c 6 then bif a then 1 else 0 else 1 else e)=if e=1/\b=true/\(c=5\/c=6)/\a=false then 0 else e:=by{by_cases f:e=1<;>cases b<;>by_cases g:c=5<;>by_cases h:c=6<;>cases a<;>simp[f,g,h,BJ,Aw]}
lemma JT(x:c2_Ctx){A w:VM}{v:L}(as:A.twQs≠0->x.w1≠0)(an:w.twQs≠0->x.w3≠0)(t:DN x.cfg ⟨x.cfg,ew0,ew1,false,v⟩ x.rr A w v (if !x.ts then x.c1 else x.c0) (A.d+w.d) (xor x.a1 x.tl1) (xor x.ts w.sh) x.c (AF x.c) (AJ x)=true):let ad:=BX false v x.q1 x.q1h x.qrev;let z:=BX true false x.q3 x.q3h x.qrev;let S:=xor x.ts w.sh;let U:=A.d+w.d;let G:=if !x.ts then x.c1 else x.c0;let r:=match x.m with|.m7=>true | _=>false;let l:ℕ := if A.twQs=0 then 0 else if x.w1==4 then 0 else 1;let j:ℕ := if A.tw10=0 then 0 else if ad.1=10 then 0 else 1;let n:ℕ := if w.tw10=0 then 0 else if(!x.ts/\((z.1=2/\z.2=false)\/z.1=4))\/(x.ts/\z.1=10)then 0 else 1;let f:ℕ := if w.twQs=0 then 0 else if x.ts&&x.w3==4 then 0 else 1;let i:ℕ := if f=1/\v=true/\(x.q1=5\/x.q1=6)/\x.qrev=false then 0 else f;let h:=if r then x.e1 else x.e0;let o:=if r then x.tl1 else x.tl0;let s:ℤ := (if r then 0 else if x.c1=1 then 1 else x.ts.toNat)+(Cd h o).toNat-(if Cc h o&&!F h 2 1 then 1 else 0);(U:ℤ)+x.c1*(s+l+j+i+n+A.sh.toNat-S.toNat)<=12\/C3 x.c1 x.c1 x.ts x.tl0 x.e0 x.w1 x.w3 A w l j i n s (BI x.e1 x.a1 x.c0 x.w1 x.e0) (BI (Bb x.e1 x.ts x.tl1) (xor x.a1 x.tl1) G x.w3 (Bb x.e0 x.ts x.tl0))\/C3 x.c1 x.c1 x.ts x.tl0 x.e0 x.w1 x.w3 A w l j i n s (BF x.e1 x.a1 x.c0 x.w1 x.e0) (BI (Bb x.e1 x.ts x.tl1) (xor x.a1 x.tl1) G x.w3 (Bb x.e0 x.ts x.tl0))\/(C1 x.e0 true (!x.a0)=true/\(C3 x.c1 1 x.ts x.tl1 x.e1 x.w1 x.w3 A w l j i n s (BF x.e0 (!x.a0) x.c0 x.w1 x.e1) (BI (Bb x.e0 x.ts x.tl0) (xor (!x.a0) x.tl0) G x.w3 (Bb x.e1 x.ts x.tl1))\/C3 x.c1 1 x.ts x.tl1 x.e1 x.w1 x.w3 A w l j i n s (BI x.e0 (!x.a0) x.c0 x.w1 x.e1) (BI (Bb x.e0 x.ts x.tl0) (xor (!x.a0) x.tl0) G x.w3 (Bb x.e1 x.ts x.tl1)))):=by{intro ad z S U G r l j n f i h o s;(have V:x.rr.cfg=x.cfg:=by{unfold c2_Ctx.rr;cases x.cfg.ts<;>rfl});(have ab:x.qe x.rr=z:=by{unfold c2_Ctx.rr c2_Ctx.qe c2_Ctx.q c2_Ctx.qh;cases x.cfg.ts<;>rfl});have ae:x.qe ⟨x.cfg,ew0,ew1,false,v⟩=ad:=rfl;have ao:x.cfg.mode=x.m:=rfl;have Y:x.cfg.c1=x.c1:=by{simp[c2_Ctx.cfg,Hs]};have aa:x.cfg.ts=x.ts:=by{simp[c2_Ctx.cfg,Ew]};have P:x.cfg.tl0=x.tl0:=by{simp[c2_Ctx.cfg,HX]};have O:x.cfg.tl1=x.tl1:=by{simp[c2_Ctx.cfg,HY]};have ai:x.cfg.a0=x.a0:=by{simp[c2_Ctx.cfg,IN]};unfold DN at t;rw[IT (x:=x) as,IV (x:=x) rfl,IW (x:=x) V,H1 (x:=x) an,ae,ab]at t;dsimp only at t;obtain⟨av,_⟩|⟨_,t⟩:=EG t;({left;have g:=Em x.hc1 (by have:=Bool.toNat_le (x.ts ^^ w.sh);simp only[Bm];omega) av;(have ac:s<=(bif r then x.tl1.toNat else add (bif beq x.c1 1 then 1 else x.ts.toNat) x.tl0.toNat:ℕ):=by{have hb:(Cd h o).toNat<=o.toNat:=by{cases o;simp[Cd];exact Bool.toNat_le _};dsimp only[s,o]at hb ⊢;by_cases R:r=true<;>obtain h1|h1:=x.hc1<;>simp[R,h1]at hb ⊢<;>split_ifs<;>omega});(have ak:(i:ℤ)<=f:=by{dsimp only[i];split_ifs<;>omega});have ay:(0:ℤ)<=x.c1:=by{have:=x.hc1;omega};simp only[ao,Y,aa,P,O,Bm]at g;simp only[Bm]at ac;dsimp only[U,S,r,l,j,n,f]at g ac ak ⊢;push_cast at g ac ak ⊢;nlinarith});{(have af:∀(k:BK Nat),Fv x.cfg f v x.c (AF x.c) (AJ x) k=k x.c (AF x.c) (AJ x) i:=λk=>by{unfold Fv;have hqr':DO x JM x.qrev:=λ_ _=>DZ Gw ⟨26,rfl,As _ 27 26 (by omega)⟩;rw[show AJ x=AZ x 0 from rfl,IS,hqr',show AZ x 0=AJ x from rfl];dsimp only[i];rw[<-K8 f x.q1 v x.qrev];change(bif beq f 1&&v then bif beq x.q1 5||beq x.q1 6 then _ else _ else _)=_;(cases(beq f 1&&v)<;>simp only[Vt,Vs]);cases(beq x.q1 5||beq x.q1 6)<;>simp only[Vt,Vs]});rw[show(if w.twQs=0 then 0 else if(x.ts&&x.w3==4)=true then 0 else 1)=f from rfl,af]at t;have ag:c2_EWBit x (bif r then ew1 else ew0) h:=by{dsimp only[h];cases r;exact x.eb0;exact x.eb1};(have ar:(bif r then x.cfg.tl1 else x.cfg.tl0)=o:=by{dsimp only[o];rw[P,O];cases r<;>rfl});simp only[show(match x.cfg.mode with|.m7=>true | _=>false)=r from rfl,ar,Ir ag,Iq ag,ag.b21,I7]at t;set b4:=bif r then 4 else add 4 (bif beq x.cfg.c1 1 then 1 else x.cfg.ts.toNat);(have⟨hg,he'⟩:=Hd (base:=b4) (a:=Cc h o) (b:=Cd h o) (e:=F h 2 1) (by dsimp only[b4];by_cases R:r=true<;>simp[R]));(have he:((if Cc h o then b4+(Cd h o).toNat-(!(F h 2 1)).toNat else b4+(Cd h o).toNat:ℕ):ℤ)-4=s:=by{rw[he'];dsimp only[b4,s];rw[Y,aa];by_cases R:r=true<;>obtain h'|h':=x.hc1<;>simp[R,h']});rw[Aw,Bm,G8]at t;unfold DH at t;simp only[Co x,U2]at t;obtain⟨hd,_⟩|⟨_,t⟩:=EG t;{left;have g:=Em x.hc1 (by have:=Bool.toNat_le (x.ts ^^ w.sh);simp only[Bm];omega) hd;simp only[Bm]at g;rw[<-he];dsimp only[U,S,l,j,n]at g ⊢;push_cast at g ⊢;linarith};replace t:=Ff x.rm1r (Ff x.rm1f t);obtain⟨aq,y,t⟩:=Gz x.hc1 hg he x.eb0 DP DP t;cases aq;swap;exact Ae (Uf (y rfl));simp only[Vs]at t;replace t:=Gy x.rm1f t;obtain⟨ap,y,t⟩:=Gz x.hc1 hg he x.eb0 H2 DP t;cases ap;swap;exact Ae (Ae (Uf (y rfl)));simp only[Vs]at t;rw[ai,DZ (I8 Bt ..) (A8 x.hw0 true (!x.a0))]at t;cases X:C1 x.e0 true (!x.a0);{simp only[X,UX,Vt,Co x]at t;exact Uk t};simp only[X,UW,Vs]at t;replace t:=Gy (x.rm0f false) (Ff x.rm0r t);obtain⟨au,y,t⟩:=Gz (Uf rfl) hg he x.eb1 H2 DP t;cases au;swap;exact Ae (Ae (Ae ⟨rfl,Uf (y rfl)⟩));simp only[Vs]at t;replace t:=Ff (x.rm0f false) t;obtain⟨am,y,t⟩:=Gz (Uf rfl) hg he x.eb1 DP DP t;cases am;{simp only[U1,Co x]at t;exact Uk t};{exact Ae (Ae (Ae ⟨rfl,Ae (y rfl)⟩))}}}
lemma JU(x:c2_Ctx){y z:VM}{t:L}(ah:z.twQs≠0->x.w3≠0)(h:CZ x.cfg ⟨x.cfg,ew0,ew1,false,t⟩ x.rr y z t (if !x.ts then x.c1 else x.c0) (add y.d z.d) (x.cfg.a0 ^^ x.cfg.tl0) (x.cfg.a1 ^^ x.cfg.tl1) (xor x.cfg.ts z.sh) x.c (AF x.c) (AJ x)=true):let R:=BX false t x.q1 x.q1h x.qrev;let w:=BX true false x.q3 x.q3h x.qrev;let O:=xor x.ts z.sh;let v:=y.d+z.d;let S:=if !x.ts then x.c1 else x.c0;let o:=match x.m with|.m6=>true | _=>false;let l:ℕ := y.twQs;let k:ℕ := if y.tw10=0 then 0 else if(R.1=2/\R.2=false)\/R.1=4 then 0 else 1;let j:ℕ := if z.twQs=0 then 0 else if !x.ts&&x.w3==4 then 0 else 1;let n:ℕ := if z.tw10=0 then 0 else if(x.ts/\((w.1=2/\w.2=false)\/w.1=4))\/(!x.ts/\w.1=10)then 0 else 1;let f:=if o then x.e0 else x.e1;let i:=if o then x.tl0 else x.tl1;let r:ℤ := (if o then 0 else if x.c0=1 then 1 else 0)+(Cc f i).toNat-(if Cd f i&&!F f 0 3 then 1 else 0);((v:ℤ)+x.c0*(r+l+k+j+n+O.toNat-y.sh.toNat)<=12\/Fe x.c0 x.ts x.tl1 x.e1 x.w3 y z l k j n r (BI x.e0 x.a0 x.c0 x.w1 x.e1) (BI (Bb x.e0 x.ts x.tl0) (xor x.a0 x.tl0) S x.w3 (Bb x.e1 x.ts x.tl1))\/(x.ts=false/\Fe x.c0 x.ts x.tl1 x.e1 x.w3 y z l k j n r (BI x.e0 x.a0 x.c0 x.w1 x.e1) (BF (Bb x.e0 x.ts x.tl0) (xor x.a0 x.tl0) S x.w3 (Bb x.e1 x.ts x.tl1))))/\DN x.cfg ⟨x.cfg,ew0,ew1,false,t⟩ x.rr y z t S v (xor x.a1 x.tl1) O x.c (AF x.c) (AJ x)=true:=by{intro R w O v S o l k j n f i r;(have U:x.rr.cfg=x.cfg:=by{unfold c2_Ctx.rr;cases x.cfg.ts<;>rfl});(have X:x.qe x.rr=w:=by{unfold c2_Ctx.rr c2_Ctx.qe c2_Ctx.q c2_Ctx.qh;cases x.cfg.ts<;>rfl});have aa:x.qe ⟨x.cfg,ew0,ew1,false,t⟩=R:=rfl;have ai:x.cfg.mode=x.m:=rfl;have V:x.cfg.c0=x.c0:=by{simp[c2_Ctx.cfg,Hr]};have G:x.cfg.ts=x.ts:=by{simp[c2_Ctx.cfg,Ew]};have P:x.cfg.tl0=x.tl0:=by{simp[c2_Ctx.cfg,HX]};have s:x.cfg.tl1=x.tl1:=by{simp[c2_Ctx.cfg,HY]};have af:x.cfg.a1=x.a1:=by{simp[c2_Ctx.cfg,IP]};have ab:add y.d z.d=v:=rfl;rw[ab,af,s,G]at h;unfold CZ at h;rw[IX (x:=x) rfl,IU (x:=x) ah,IY (x:=x) U,aa,X]at h;dsimp only at h;obtain⟨ao,hN⟩|⟨_,h⟩:=EG h;({refine⟨Uf ?_,hN⟩;have g:=Em x.hc0 (by have:=Bool.toNat_le y.sh;simp only[Bm];omega) ao;(have Y:r<=(bif o then x.tl0.toNat else add (bif beq x.c0 1 then 1 else 0) x.tl1.toNat:ℕ):=by{have hb:(Cc f i).toNat<=i.toNat:=by{cases i;simp[Cc];exact Bool.toNat_le _};dsimp only[r,i]at hb ⊢;by_cases A:o=true<;>obtain h0|h0:=x.hc0<;>simp[A,h0]at hb ⊢<;>split_ifs<;>omega});have ar:(0:ℤ)<=x.c0:=by{have:=x.hc0;omega};simp only[ai,V,P,s,Bm]at g;simp only[Bm]at Y;dsimp only[v,O,o,l,k,j,n]at g Y ⊢;push_cast at g Y ⊢;nlinarith});{have ac:c2_EWBit x (bif o then ew0 else ew1) f:=by{dsimp only[f];cases o;exact x.eb1;exact x.eb0};(have am:(bif o then x.cfg.tl0 else x.cfg.tl1)=i:=by{dsimp only[i];rw[P,s];cases o<;>rfl});simp only[show(match x.cfg.mode with|.m6=>true | _=>false)=o from rfl,am,Iq ac,Ir ac,ac.b03,I7]at h;set b4:=bif o then 4 else add 4 (bif beq x.cfg.c0 1 then 1 else 0);(have⟨hg,he'⟩:=Hd (base:=b4) (a:=Cd f i) (b:=Cc f i) (e:=F f 0 3) (by dsimp only[b4];by_cases A:o=true<;>simp[A]));(have he:((if Cd f i then b4+(Cc f i).toNat-(!(F f 0 3)).toNat else b4+(Cc f i).toNat:ℕ):ℤ)-4=r:=by{rw[he'];dsimp only[b4,r];rw[V];by_cases A:o=true<;>obtain h'|h':=x.hc0<;>simp[A,h']});rw[Aw,Bm,G8]at h;unfold EX at h;obtain⟨hd,hN⟩|⟨_,h⟩:=EG h;{refine⟨Uf ?_,hN⟩;have g:=Em x.hc0 (by have:=Bool.toNat_le y.sh;simp only[Bm];omega) hd;simp only[Bm]at g;rw[<-he];dsimp only[v,O,l,k,j,n]at g ⊢;push_cast at g ⊢;linarith};simp only[Co x,Vs]at h;replace h:=Ff x.rm0r (Ff (x.rm0f false) h);obtain⟨al,ae,h⟩:=JS hg he DP h;cases al;swap;{simp only[Vt]at h;exact⟨Ae (Uf (ae rfl)),h⟩};simp only[Vs]at h;by_cases ad:x.ts=false;{rw[show(!x.cfg.ts)=true by simp[G,ad],Vt]at h;replace h:=Gy x.rm0r h;obtain⟨aj,ae,h⟩:=JS hg he H2 h;cases aj;swap;{simp only[Vt]at h;exact⟨Ae (Ae ⟨ad,ae rfl⟩),h⟩};simp only[Vs,Co x]at h;exact Uk h};{rw[show(!x.cfg.ts)=false by simp[G,ad],Vs,Co x]at h;exact Uk h}}}
lemma LX(x:c2_Ctx)(a b:L)(k:BK VM):(bif !x.cfg.ts then Ej x.rr (x.cfg.a1 ^^ x.cfg.tl1) x.cfg.c1 (x.cfg.a0 ^^ x.cfg.tl0) x.cfg.c0 a b x.c (AF x.c) (AJ x) k else Ej x.rr (x.cfg.a0 ^^ x.cfg.tl0) x.cfg.c0 (x.cfg.a1 ^^ x.cfg.tl1) x.cfg.c1 a b x.c (AF x.c) (AJ x) k)=k x.c (AF x.c) (AJ x) (if !x.ts then AI (Bb x.e1 x.ts x.tl1) (xor x.a1 x.tl1) x.c1 (Bb x.e0 x.ts x.tl0) (xor x.a0 x.tl0) x.c0 x.w3 (BX Q K x.q3 x.q3h x.qrev).1 (BX Q K x.q3 x.q3h x.qrev).2 a b else AI (Bb x.e0 x.ts x.tl0) (xor x.a0 x.tl0) x.c0 (Bb x.e1 x.ts x.tl1) (xor x.a1 x.tl1) x.c1 x.w3 (BX Q K x.q3 x.q3h x.qrev).1 (BX Q K x.q3 x.q3h x.qrev).2 a b):=by{have e:x.cfg.ts=x.ts:=by{simp[c2_Ctx.cfg,Ew]};have j:x.cfg.c0=x.c0:=by{simp[c2_Ctx.cfg,Hr]};have m:x.cfg.c1=x.c1:=by{simp[c2_Ctx.cfg,Hs]};have l:x.cfg.a0=x.a0:=by{simp[c2_Ctx.cfg,IN]};have i:x.cfg.a1=x.a1:=by{simp[c2_Ctx.cfg,IP]};have g:x.cfg.tl0=x.tl0:=by{simp[c2_Ctx.cfg,HX]};have f:x.cfg.tl1=x.tl1:=by{simp[c2_Ctx.cfg,HY]};unfold c2_Ctx.rr;cases h:x.cfg.ts;{simp only[UX,Vt,e.symm.trans h,↓reduceIte];have h':=Fy (a0:=x.cfg.a1 ^^ x.cfg.tl1) (c0:=x.cfg.c1) (a1:=x.cfg.a0 ^^ x.cfg.tl0) (c1:=x.cfg.c0) (p21:=a) (ps1:=b) (k:=k) x.rm1r;refine h'.trans (Vw (k x.c (AF x.c) (AJ x)) ?_);simp only[c2_Ctx.e0r,c2_Ctx.e1r,c2_Ctx.w,c2_Ctx.qe,c2_Ctx.q,c2_Ctx.qh,l,i,j,m,g,f,e.symm.trans h,↓reduceIte]};{simp only[UW,Vs,e.symm.trans h,UV,↓reduceIte];have h':=Fy (a0:=x.cfg.a0 ^^ x.cfg.tl0) (c0:=x.cfg.c0) (a1:=x.cfg.a1 ^^ x.cfg.tl1) (c1:=x.cfg.c1) (p21:=a) (ps1:=b) (k:=k) x.rm0r;refine h'.trans (Vw (k x.c (AF x.c) (AJ x)) ?_);simp only[c2_Ctx.e0r,c2_Ctx.e1r,c2_Ctx.w,c2_Ctx.qe,c2_Ctx.q,c2_Ctx.qh,l,i,j,m,g,f,e.symm.trans h,↓reduceIte]}}
lemma MV(x:c2_Ctx){a:VM}(e:a.twQs≠0->x.w3≠0)(k:BK L):Jp x.cfg a x.c (AF x.c) (AJ x) k=k x.c (AF x.c) (AJ x) (x.ts&&a.twQs==1&&x.w3==2):=by{have b:x.cfg.ts=x.ts:=by{simp[c2_Ctx.cfg,Ew]};unfold Jp;cases f:(x.cfg.ts&&beq a.twQs 1);{simp only[Vs];simp only[BJ,b]at f;simp[f]};{simp only[Vt];simp only[BJ,b]at f;have g:a.twQs≠0:=by{have:=(UU.mp f).2;simp only[Vp]at this;omega};rw[Ez (x:=x) (is3:=Q) (e g)];simp[f,c2_Ctx.w]}}
lemma JV(x:c2_Ctx){b a:VM}{i:L}(l:a.ok=Q)(h:(bif !a.ok then Q else bif !ble (add (add b.d a.d) (KX x.cfg.c0 x.cfg.c1)) 12 then Bs x.cfg x.c (AF x.c)else bif JL b.sh (xor x.cfg.ts a.sh)&&!b.freeOpp&&!a.freeOpp&&!ble (add (add b.d a.d) (add x.cfg.c0 x.cfg.c1)) 12 then Bs x.cfg x.c (AF x.c)else CZ x.cfg ⟨x.cfg,ew0,ew1,K,i⟩ x.rr b a i (bif !x.cfg.ts then x.cfg.c1 else x.cfg.c0) (add b.d a.d) (x.cfg.a0 ^^ x.cfg.tl0) (x.cfg.a1 ^^ x.cfg.tl1) (xor x.cfg.ts a.sh) x.c (AF x.c) (AJ x))=Q):b.d+a.d+min x.c0 x.c1<=12/\(b.sh=xor x.ts a.sh->b.freeOpp=K->a.freeOpp=K->b.d+a.d+x.c0+x.c1<=12)/\CZ x.cfg ⟨x.cfg,ew0,ew1,K,i⟩ x.rr b a i (if !x.ts then x.c1 else x.c0) (add b.d a.d) (x.cfg.a0 ^^ x.cfg.tl0) (x.cfg.a1 ^^ x.cfg.tl1) (xor x.cfg.ts a.sh) x.c (AF x.c) (AJ x)=Q:=by{have j:x.cfg.ts=x.ts:=by{simp[c2_Ctx.cfg,Ew]};have g:x.cfg.c0=x.c0:=by{simp[c2_Ctx.cfg,Hr]};have f:x.cfg.c1=x.c1:=by{simp[c2_Ctx.cfg,Hs]};rw[l]at h;simp only[UW,Vs,Co x]at h;cases e:!ble (add (add b.d a.d) (KX x.cfg.c0 x.cfg.c1)) 12;swap;{simp only[e,Vt]at h;exact Uk h};simp only[e,Vs]at h;cases k:(JL b.sh (xor x.cfg.ts a.sh)&&!b.freeOpp&&!a.freeOpp&&!ble (add (add b.d a.d) (add x.cfg.c0 x.cfg.c1)) 12);swap;{simp only[k,Vt]at h;exact Uk h};simp only[k,Vs]at h;refine⟨by simp only[g,f,K7 x.hc0 x.hc1,Bool.not_eq_false',Fw,Bm,VG]at e;exact e,λn o m=>by simp only[g,f,j,n,o,m,G7,beq_self_eq_true,UX,U0,Bool.not_eq_false',Fw,Bm,VG]at k;omega,?_⟩;(rw[show(bif !x.cfg.ts then x.cfg.c1 else x.cfg.c0)=(if !x.ts then x.c1 else x.c0)by rw[j,g,f];cases x.ts<;>rfl]at h);exact h}
lemma JW(x:c2_Ctx)(G:CH x.m x.c0 x.c1 x.ts x.a0 x.a1 x.tl0 x.tl1=Q):let j:=Bb x.e0 x.ts x.tl0;let l:=Bb x.e1 x.ts x.tl1;let i:=xor x.a0 x.tl0;let k:=xor x.a1 x.tl1;let b:=BX Q K x.q3 x.q3h x.qrev;let a:=if !x.ts then AI l k x.c1 j i x.c0 x.w3 b.1 b.2 K K else AI j i x.c0 l k x.c1 x.w3 b.1 b.2 K K;let g:=x.ts&&a.twQs==1&&x.w3==2;let r:=BX K g x.q1 x.q1h x.qrev;let e:=AI x.e0 x.a0 x.c0 x.e1 x.a1 x.c1 x.w1 r.1 r.2 (7<=a.d) (7<=a.d&&!a.freeOpp);let f:=if 7<=e.d then(if !x.ts then AI l k x.c1 j i x.c0 x.w3 b.1 b.2 Q (!e.freeOpp)else AI j i x.c0 l k x.c1 x.w3 b.1 b.2 Q (!e.freeOpp))else a;a.ok=Q->e.ok=Q->f.ok=Q->e.d+f.d+min x.c0 x.c1<=12/\(e.sh=xor x.ts f.sh->e.freeOpp=K->f.freeOpp=K->e.d+f.d+x.c0+x.c1<=12)/\(e.twQs≠0->x.w1≠0)/\(f.twQs≠0->x.w3≠0)/\CZ x.cfg ⟨x.cfg,ew0,ew1,K,g⟩ x.rr e f g (if !x.ts then x.c1 else x.c0) (add e.d f.d) (x.cfg.a0 ^^ x.cfg.tl0) (x.cfg.a1 ^^ x.cfg.tl1) (xor x.cfg.ts f.sh) x.c (AF x.c) (AJ x)=Q:=by{intro j l i k b a g r e f z t v;have P:x.cfg.c0=x.c0:=by{simp[c2_Ctx.cfg,Hr]};have A:x.cfg.c1=x.c1:=by{simp[c2_Ctx.cfg,Hs]};have U:x.cfg.a0=x.a0:=by{simp[c2_Ctx.cfg,IN]};have y:x.cfg.a1=x.a1:=by{simp[c2_Ctx.cfg,IP]};have h:Gd x.cfg x.c (AF x.c) (AJ x)=Q := JP _ _ 0 (GJ x.hw0 x.hw1 x.hv) ⟨Uf rfl,Uf rfl,by omega⟩ G;(have s:a.twQs≠0->x.w3≠0:=λR O=>R (by dsimp only[a];rw[O];split_ifs<;>exact Dz ..));have ab:e.twQs≠0->x.w1≠0:=λR O=>R (by dsimp only[e];rw[O];exact Dz ..);(have X:f.twQs≠0->x.w3≠0:=λR O=>R (by dsimp only[f,a];rw[O];split_ifs<;>exact Dz ..));unfold Gd at h;dsimp only at h;have h:=(LX x K K _).symm.trans h;have n:(if(!x.ts)=Q then AI l k x.c1 j i x.c0 x.w3 b.1 b.2 K K else AI j i x.c0 l k x.c1 x.w3 b.1 b.2 K K)=a:=rfl;rw[n,z,UW,Vs]at h;have h:=(MV x s _).symm.trans h;have h:=(Fy (a0:=x.cfg.a0) (c0:=x.cfg.c0) (a1:=x.cfg.a1) (c1:=x.cfg.c1) (p21:=ble 7 a.d) (ps1:=ble 7 a.d&&!a.freeOpp) (x.rm0f g)).symm.trans h;have o:AI x.e0 x.cfg.a0 x.cfg.c0 x.e1 x.cfg.a1 x.cfg.c1 (x.w K) (x.qe ⟨x.cfg,ew0,ew1,K,g⟩).1 (x.qe ⟨x.cfg,ew0,ew1,K,g⟩).2 (ble 7 a.d) (ble 7 a.d&&!a.freeOpp)=e:=by{simp only[Fw,c2_Ctx.w,c2_Ctx.qe,c2_Ctx.q,c2_Ctx.qh,U,y,P,A,UV,↓reduceIte,e,r]};rw[o,t,UW,Vs]at h;have h':(bif !f.ok then Q else bif !ble (add (add e.d f.d) (KX x.cfg.c0 x.cfg.c1)) 12 then Bs x.cfg x.c (AF x.c)else bif JL e.sh (xor x.cfg.ts f.sh)&&!e.freeOpp&&!f.freeOpp&&!ble (add (add e.d f.d) (add x.cfg.c0 x.cfg.c1)) 12 then Bs x.cfg x.c (AF x.c)else CZ x.cfg ⟨x.cfg,ew0,ew1,K,g⟩ x.rr e f g (bif !x.cfg.ts then x.cfg.c1 else x.cfg.c0) (add e.d f.d) (x.cfg.a0 ^^ x.cfg.tl0) (x.cfg.a1 ^^ x.cfg.tl1) (xor x.cfg.ts f.sh) x.c (AF x.c) (AJ x))=Q:=by{by_cases V:7<=e.d;{rw[show ble 7 e.d=Q by simp[Fw,V],Vt]at h;have h:=(LX x Q (!e.freeOpp) _).symm.trans h;dsimp only[f];rw[Vu V];exact h};{rw[show ble 7 e.d=K by simp[Fw,V],Vs]at h;dsimp only[f];rw[Vv V,z];exact h}};obtain⟨Y,aa,S⟩:=JV x v h';exact⟨Y,aa,ab,X,S⟩}
lemma J5{m:M3C}{q r:ℕ}{n G U h f:L}{S R:At}{w1 A q1 q3:ℕ}{q1h q3h qrev:L}(av:q=1\/q=2)(ax:r=1\/r=2)(hv:CQ m q r G U h f S R)(al:CR (Bu m q r n G U h f).noW0 S R w1)(ak:CR (if n then(Bu m q r n G U h f).noW0 else(Bu m q r n G U h f).noW1) (Bb S n h) (Bb R n f) A)(ao:Da (Bu m q r n G U h f).noW1 (Bu m q r n G U h f).noW0 q1)(an:Da (if n then(Bu m q r n G U h f).noW1 else(Bu m q r n G U h f).noW0) (if n then(Bu m q r n G U h f).noW0 else(Bu m q r n G U h f).noW1) q3)(au:CH m q r n G U h f=Q):let w:=Bb S n h;let y:=Bb R n f;let ac:=xor G h;let X:=xor U f;let o:=BX Q K q3 q3h qrev;let z:=if !n then AI y X r w ac q A o.1 o.2 K K else AI w ac q y X r A o.1 o.2 K K;let ah:=n&&z.twQs==1&&A==2;let ab:=BX K ah q1 q1h qrev;let O:=AI S G q R U r w1 ab.1 ab.2 (7<=z.d) (7<=z.d&&!z.freeOpp);let V:=if 7<=O.d then(if !n then AI y X r w ac q A o.1 o.2 Q (!O.freeOpp)else AI w ac q y X r A o.1 o.2 Q (!O.freeOpp))else z;z.ok=Q->O.ok=Q->V.ok=Q->let aj:=xor n V.sh;let ai:=O.d+V.d;let aa:=if !n then r else q;let af:=match m with|.m6=>Q | _=>K;let ae:=match m with|.m7=>Q | _=>K;let j:ℕ := O.twQs;let k:ℕ := if O.tw10=0 then 0 else if(ab.1=2/\ab.2=K)\/ab.1=4 then 0 else 1;let i:ℕ := if V.twQs=0 then 0 else if !n&&A==4 then 0 else 1;let l:ℕ := if V.tw10=0 then 0 else if(n/\((o.1=2/\o.2=K)\/o.1=4))\/(!n/\o.1=10)then 0 else 1;let c:ℕ := if O.twQs=0 then 0 else if w1==4 then 0 else 1;let a:ℕ := if O.tw10=0 then 0 else if ab.1=10 then 0 else 1;let e:ℕ := if V.tw10=0 then 0 else if(!n/\((o.1=2/\o.2=K)\/o.1=4))\/(n/\o.1=10)then 0 else 1;let g:ℕ := if V.twQs=0 then 0 else if n&&A==4 then 0 else 1;let b:ℕ := if g=1/\ah=Q/\(q1=5\/q1=6)/\qrev=K then 0 else g;let s:=if af then S else R;let Y:=if af then h else f;let P:ℤ := (if af then 0 else if q=1 then 1 else 0)+(Cc s Y).toNat-(if Cd s Y&&!F s 0 3 then 1 else 0);let t:=if ae then R else S;let ad:=if ae then f else h;let v:ℤ := (if ae then 0 else if r=1 then 1 else n.toNat)+(Cd t ad).toNat-(if Cc t ad&&!F t 2 1 then 1 else 0);ai+min q r<=12/\(O.sh=aj->O.freeOpp=K->V.freeOpp=K->ai+q+r<=12)/\((ai:ℤ)+q*(P+j+k+i+l+aj.toNat-O.sh.toNat)<=12\/Fe q n f R A O V j k i l P (BI S G q w1 R) (BI w ac aa A y)\/(n=K/\Fe q n f R A O V j k i l P (BI S G q w1 R) (BF w ac aa A y)))/\((ai:ℤ)+r*(v+c+a+b+e+O.sh.toNat-aj.toNat)<=12\/C3 r r n h S w1 A O V c a b e v (BI R U q w1 S) (BI y X aa A w)\/C3 r r n h S w1 A O V c a b e v (BF R U q w1 S) (BI y X aa A w)\/(C1 S Q (!G)=Q/\(C3 r 1 n f R w1 A O V c a b e v (BF S (!G) q w1 R) (BI w (xor (!G) h) aa A y)\/C3 r 1 n f R w1 A O V c a b e v (BI S (!G) q w1 R) (BI w (xor (!G) h) aa A y)))):=by{intro w y ac X o z aE ab O V aw ap ar aj ai aa af ae j k i l c a e g b s Y P t ad v;let x:c2_Ctx:=⟨m,q,r,n,G,U,h,f,S,R,w1,A,q1,q3,q1h,q3h,qrev,av,ax,hv,al,ak,ao,an⟩;obtain⟨ay,az,aB,as,am⟩:=JW x au aw ap ar;obtain⟨hP,hN⟩:=JU x as am;exact⟨ay,az,hP,JT x aB as hN⟩}
def CS(m:M3C)(b a:ℕ)(c:L):Prop :=
 match m with
 | .m0=>b=1/\a=1
 | .m1=>b=1/\a=2
 | .m2=>b=2/\a=1
 | .m3=>b=2/\a=2
 | .m4=>(b=1\/b=2)/\a=2
 | .m5=>b=2/\(a=1\/a=2)
 | .m6=>(b=1\/b=2)/\(a=1\/a=2)
 | .m7=>(b=1\/b=2)/\(a=1\/a=2)/\c=Q
lemma CL{n:ℕ}{i:VI n}{p:Fin n}{d a:L}(h:Ak (J i p) d a):∃m∈i,m.tid=p/\m.s1=d/\m.l1=a:=by{obtain j|f|g:=h;{obtain⟨m,e,b,c,_⟩:=j;exact⟨m,e,b,Vw Prod.fst c,Vw Prod.snd c⟩};{obtain⟨m,e,b,c,_⟩:=f.1;exact⟨m,e,b,Vw Prod.fst c,Vw Prod.snd c⟩};{obtain⟨m,e,b,c,_⟩:=g.1;exact⟨m,e,b,Vw Prod.fst c,Vw Prod.snd c⟩}}
lemma FB{n:ℕ}{i:VI n}{p:Fin n}{d a:L}(h:Ak (J i p) d a):∃m∈i,m.tid=p/\m.s2=!d/\m.l2=a:=by{obtain j|f|g:=h;{obtain⟨m,e,b,_,c⟩:=j;exact⟨m,e,b,Vw Prod.fst c,Vw Prod.snd c⟩};{obtain⟨m,e,b,_,c⟩:=f.2;exact⟨m,e,b,Vw Prod.fst c,Vw Prod.snd c⟩};{obtain⟨m,e,b,_,c⟩:=g.2;exact⟨m,e,b,Vw Prod.fst c,Vw Prod.snd c⟩}}
lemma DC{n:ℕ}{c:Z n}{d a:L}(p:VJ n c d)(e:p.kind.activeBit=T a):Ak (c p.tid) d a:=by{cases b:p.kind with| alt1=>{simp[PumpKind.activeBit,b]at e} | pres1 a'=>{simp[PumpKind.activeBit,b]at e;subst a';exact Uf (by simpa[b]using p.valid)} | pres2A a'=>{simp[PumpKind.activeBit,b]at e;subst a';exact Ae (Uf (by simpa[b]using p.valid))} | pres2B a'=>{simp[PumpKind.activeBit,b]at e;subst a';exact Ae (Ae (by simpa[b]using p.valid))}}
lemma FQ{n:ℕ}{b:Z n}{d a:L}(t:Uh n)(p:VJ n b d)(j:p.kind.activeBit=T a):∃p':VJ n (Az t (Aq b)) (xor t.1 (!d)),p'.tid=p.tid/\p'.kind.activeBit=T (xor a (t.2 p.tid))/\p'.kind.cost=p.kind.cost/\p'.kind.isAlt=K:=by{(have i:∀x y:L,xor y (xor x y)=x:=λx y=>by{cases x<;>cases y<;>rfl});(have f:∀x y:L,xor y (!(xor x y))=!x:=λx y=>by{cases x<;>cases y<;>rfl});(have c:xor t.1 (!(xor t.1 (!d)))=d:=by{cases t.1<;>cases d<;>rfl});(have e:xor t.1 (xor t.1 (!d))=!d:=by{cases t.1<;>cases d<;>rfl});cases g:p.kind with| alt1=>{simp[PumpKind.activeBit,g]at j} | pres1 a'=>{simp[PumpKind.activeBit,g]at j;subst a';refine⟨⟨p.tid,.pres1 (xor a (t.2 p.tid)),?_⟩,rfl,rfl,rfl,rfl⟩;have h:b p.tid (d,a) (!d,a):=by{simpa[g,Ai]using p.valid};simpa[Ai,Az,Aq,i,c,e]using h} | pres2A a'=>{simp[PumpKind.activeBit,g]at j;subst a';refine⟨⟨p.tid,.pres2B (xor a (t.2 p.tid)),?_⟩,rfl,rfl,rfl,rfl⟩;have h:b p.tid (d,a) (d,!a)/\b p.tid (d,!a) (!d,a):=by{simpa[g,AU]using p.valid};exact⟨by simpa[Az,Aq,i,f,c,e]using h.2,by simpa[Az,Aq,i,f,c,e]using h.1⟩} | pres2B a'=>{simp[PumpKind.activeBit,g]at j;subst a';refine⟨⟨p.tid,.pres2A (xor a (t.2 p.tid)),?_⟩,rfl,rfl,rfl,rfl⟩;have h:b p.tid (d,a) (!d,!a)/\b p.tid (!d,!a) (!d,a):=by{simpa[g,A3]using p.valid};exact⟨by simpa[Az,Aq,i,f,c,e]using h.2,by simpa[Az,Aq,i,f,c,e]using h.1⟩}}
lemma CC{n:ℕ}{P:Z n}{s t:Uh n}{c b:VI n}(g:H P s (c++b) t){q:Fin n}{m1 m2:VH n}(h:m1∈c)(m:m2∈b)(i:m1.tid=q)(o:m2.tid=q)(r:m1.l2=Q)(l:m2.l1=K):∃w y,J (c++b) q (w,Q) (y,K):=by{obtain⟨A,R,rfl⟩:=Va h;obtain⟨U,S,rfl⟩:=Va m;have j:(A++m1::R)++(U++m2::S)=(A++[m1])++(R++U)++(m2::S):=by{simp[append_assoc]};rw[j]at g ⊢;obtain⟨v,k,h3⟩:=Ax.mp g;obtain⟨u,V,X⟩:=Ax.mp k;have G:u.2 q=Q:=by{obtain⟨u0,_,e⟩:=Ax.mp V;obtain⟨_,_,_,a⟩:=e;simp only[H]at a;have:=Vw (λst:Uh n=>st.2 q) a;simpa[Ag,i,r]using this.symm};have O:v.2 q=K:=by{obtain⟨_,f,_,_⟩:=h3;rw[o]at f;exact f.trans l};obtain⟨w,y,z⟩:=AV X (by rw[G,O];decide);rw[G,O]at z;exact⟨w,y,Au (λx Y=>by simp only[U8,U7]at Y ⊢;tauto) _ _ _ z⟩}
lemma Gg{n:ℕ}{P:Z n}{s t:Uh n}{f:VI n}(i:H P s f t){q:Fin n}{m:VH n}(r:m∈f)(k:m.tid=q)(o:m.l2≠t.2 q):∃g h,J f q (g,m.l2) (h,t.2 q):=by{obtain⟨a,b,rfl⟩:=Va r;obtain⟨u,_,c⟩:=Ax.mp i;obtain⟨_,_,_,l⟩:=c;have e:(Ag u m).2 q=m.l2:=by{simp[Ag,k]};obtain⟨g,h,j⟩:=AV l (by rw[e];exact o);rw[e]at j;exact⟨g,h,Au (λx v=>by simp[v]) _ _ _ j⟩}
lemma FR{n:ℕ}{P:Z n}{s t:Uh n}{f:VI n}(i:H P s f t){q:Fin n}{m:VH n}(v:m∈f)(l:m.tid=q)(o:s.2 q≠m.l1):∃g h,J f q (g,s.2 q) (h,m.l1):=by{obtain⟨a,b,rfl⟩:=Va v;obtain⟨u,r,c⟩:=Ax.mp i;obtain⟨_,e,_,_⟩:=c;have k:u.2 q=m.l1:=by{rw[l]at e;exact e};obtain⟨g,h,j⟩:=AV r (by rw[k];exact o);rw[k]at j;exact⟨g,h,Au (λx w=>by simp[w]) _ _ _ j⟩}
lemma BY{n:ℕ}{b:Z n}(i:Fin n)(d a:L):C1 (I b i) d a=Q↔Ai (b i) d a:=by{cases d<;>cases a<;>simp[C1,Ai,F,A9,AA]}
lemma EA{n:ℕ}{b:Z n}(i:Fin n)(d a:L):HJ (I b i) d a=Q↔AU (b i) d a:=by{cases d<;>cases a<;>simp[HJ,AU,F,A9,AA]}
lemma EB{n:ℕ}{b:Z n}(i:Fin n)(d a:L):HK (I b i) d a=Q↔A3 (b i) d a:=by{cases d<;>cases a<;>simp[HK,A3,F,A9,AA]}
lemma JX{n:ℕ}{b:Z n}(i:Fin n)(d a:L):Cg (I b i) d a=Q↔Ak (b i) d a:=by{simp only[Cg,or_eq_true,BY,EA,EB,Ak,or_assoc]}
lemma Fg{n:ℕ}{a:Z n}(i:Fin n)(d:L):Ch (I a i) d=Q↔Af (a i) d:=by{cases d<;>simp[Ch,Af,F,A9,AA]}
lemma D1{b:L}(h:b=Q->False):b=K:=by{cases b;rfl;exact Vx rfl h}
lemma BL{n:ℕ}{c:VI n}{t:Uh n}(f:H (J c) (K,D) c t){i:Fin n}{d a:L}(w:Ak (J c i) d a):Cb (I (J c) i) K (t.2 i)=Q/\Cb (I (J c) i) K a=Q/\Cb (I (J c) i) a (t.2 i)=Q:=by{(have e:∀q l,(q≠l->∃h j,J c i (h,q) (j,l))->Cb (I (J c) i) q l=Q:=by{(intro q l k;cases q<;>cases l);rfl;({obtain⟨h,j,s⟩:=k (by decide);cases h<;>cases j<;>simp[Cb,F,A9,AA.mpr s]});({obtain⟨h,j,s⟩:=k (by decide);cases h<;>cases j<;>simp[Cb,F,A9,AA.mpr s]});rfl});refine⟨e _ _ λb=>by simpa using AV f b,e _ _ λb=>?_,e _ _ λb=>?_⟩;{obtain⟨m,v,r,_,g⟩:=CL w;simpa[g]using FR f v r (by simpa[g]using b)};{obtain⟨m,v,r,_,o⟩:=FB w;simpa[o]using Gg f v r (by simpa[o]using b)}}
lemma FZ{n:ℕ}{P:Z n}{s t:Uh n}{r:VI n}(m:H P s r t){q:Fin n}(a:∀j k,¬J r q (j,Q) (k,K)){z A O G:L}(R:J r q (z,K) (A,Q))(S:J r q (O,K) (G,Q)):z=O/\A=G:=by{obtain⟨m1,v,c,b,f⟩:=R;obtain⟨m2,g,i,o,e⟩:=S;by_contra hne;have l:m1≠m2:=λh=>by{subst h;exact hne ⟨(Vw Prod.fst b).symm.trans (Vw Prod.fst o),(Vw Prod.fst f).symm.trans (Vw Prod.fst e)⟩};obtain⟨w,y,rfl⟩:=Va v;have hm2':m2∈w\/m2∈y:=by{simp only[U8,U7]at g;obtain h|rfl|h:=g;exact Uf h;exact Vx rfl l;exact Ae h};obtain h|h:=hm2';{have htr':H P s (w++(m1::y)) t:=m;obtain⟨j,k,x⟩:=CC htr' h U6 i c (Vw Prod.snd e) (Vw Prod.snd b);exact a j k x};{have htr':H P s ((w++[m1])++y) t:=by{simpa[append_assoc]using m};obtain⟨j,k,x⟩:=CC htr' (by simp) h c i (Vw Prod.snd f) (Vw Prod.snd o);exact a j k (by simpa[append_assoc]using x)}}
lemma JY{n:ℕ}{c:Z n}{q:Fin n}{w:ℕ}(e:Av c q w)(b:∀a,¬Ai (c q) K a):w≠1/\w≠4:=by{obtain⟨rfl,h⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_,h,_⟩:=e;exact Vx h (b K);{exact⟨by omega,by omega⟩};{exact⟨by omega,by omega⟩};exact Vx h (b Q)}
lemma JZ{n:ℕ}{c:Z n}{q:Fin n}{e:ℕ}(f:Am c q e):((∀a,¬Ai (c q) K a)->e≠6/\e≠7/\e≠10)/\((∀a,¬Ai (c q) Q a)->e≠1/\e≠4):=by{constructor;({intro b;obtain⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_,h,_⟩|⟨rfl,h⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_,h,_⟩:=f;all_goals first|exact Vx h (b K)|exact Vx h (b Q)|exact⟨by omega,by omega,by omega⟩});{intro b;obtain⟨rfl,h⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_,h,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩:=f;all_goals first|exact Vx h (b K)|exact Vx h (b Q)|exact⟨by omega,by omega⟩}}
lemma Iu{n:ℕ}{b:VI n}{c:Z n}(a:∀i u v,J b i u v->c i u v){q:Fin n}{w:ℕ}(r:Av (J b) q w):∃w',Av c q w'/\(w'=2\/w'=4->∃m∈b,m.tid=q/\m.l2=Q):=by{obtain⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,k,o⟩|⟨rfl,k,o,_⟩:=r;{exact⟨1,Uf ⟨rfl,a _ _ _ h⟩,by omega⟩};{obtain⟨m,g,e,l,j⟩:=h;exact⟨2,Ae (Uf ⟨rfl,a _ _ _ ⟨m,g,e,l,j⟩⟩),λ_=>⟨m,g,e,Vw Prod.snd j⟩⟩};{exact⟨3,Ae (Ae (Uf ⟨rfl,a _ _ _ k,a _ _ _ o⟩)),by omega⟩};{by_cases f:c q Ac Ui;{exact⟨3,Ae (Ae (Uf ⟨rfl,a _ _ _ k,f⟩)),by omega⟩};{obtain⟨m,g,e,l,j⟩:=k;exact⟨4,Ae (Ae (Ae ⟨rfl,a _ _ _ ⟨m,g,e,l,j⟩,a _ _ _ o,f⟩)),λ_=>⟨m,g,e,Vw Prod.snd j⟩⟩}}}
lemma He{n:ℕ}{e:VI n}{g:Z n}(c:∀i u v,J e i u v->g i u v){q:Fin n}{s:ℕ}(G:Am (J e) q s):∃qk',Am g q qk'/\(7<=s->7<=qk')/\(qk'=5\/qk'=6->s=5\/s=6)/\(qk'=2\/qk'=4\/qk'=6\/qk'=8\/qk'=10->∃m∈e,m.tid=q/\m.l2=Q):=by{have f:∀{s1 l1 s2},J e q (s1,l1) (s2,Q)->∃m∈e,m.tid=q/\m.l2=Q:=λ⟨m,A,y,_,O⟩=>⟨m,A,y,Vw Prod.snd O⟩;let t:Prop:=∃qk',Am g q qk'/\(7<=s->7<=qk')/\(qk'=5\/qk'=6->s=5\/s=6) /\ (qk'=2\/qk'=4\/qk'=6\/qk'=8\/qk'=10->∃m∈e,m.tid=q/\m.l2=Q);have x:¬7<=s->(g q Ab Ac\/g q Ui Aa)->g q Aa Ab->t := λz a b=>⟨3,by simp[Am];exact⟨a,b⟩,λh=>Vx h z,by omega,by omega⟩;have w:g q Ab Ac->g q Ac Ui->t := λa b=>⟨9,by simp[Am];exact⟨a,b⟩,by omega,by omega,by omega⟩;obtain⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,j,o⟩|⟨rfl,j,o,_⟩|⟨rfl,j,o,_⟩|⟨rfl,j,o,_,_,_⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,j,o⟩|⟨rfl,j,o,_⟩:=G;{exact⟨1,by simp[Am,c _ _ _ h],by omega,by omega,by omega⟩};{exact⟨2,by simp[Am,c _ _ _ h],by omega,by omega,λ_=>f h⟩};{exact x (by omega) (j.imp (c _ _ _) (c _ _ _)) (c _ _ _ o)};{by_cases r:g q Aa Ab;exact x (by omega) (j.imp (c _ _ _) (c _ _ _)) r;exact⟨4,by simp[Am];exact⟨j.imp (c _ _ _) (c _ _ _),c _ _ _ o,r⟩,by omega,by omega,λ_=>j.elim f f⟩};{by_cases l:g q Ab Ac;exact w l (c _ _ _ o);exact⟨5,by simp[Am];exact⟨c _ _ _ j,c _ _ _ o,l⟩,by omega,λ_=>Uf rfl,by omega⟩};{by_cases r:g q Aa Ab;exact x (by omega) (Ae (c _ _ _ j)) r;by_cases l:g q Ab Ac;{by_cases k:g q Ac Ui;exact w l k;exact⟨10,by simp[Am];exact⟨l,c _ _ _ o,k⟩,by omega,by omega,λ_=>f j⟩};{by_cases k:g q Ac Ui;{exact⟨5,by simp[Am];exact⟨c _ _ _ j,k,l⟩,by omega,λ_=>Ae rfl,by omega⟩};{exact⟨6,by simp[Am];exact⟨c _ _ _ j,c _ _ _ o,l,k,r⟩,by omega,λ_=>Ae rfl,λ_=>f j⟩}}};{exact⟨7,by simp[Am,c _ _ _ h],by omega,by omega,by omega⟩};{exact⟨8,by simp[Am,c _ _ _ h],by omega,by omega,λ_=>f h⟩};exact w (c _ _ _ j) (c _ _ _ o);{by_cases k:g q Ac Ui;exact w (c _ _ _ j) k;exact⟨10,by simp[Am];exact⟨c _ _ _ j,c _ _ _ o,k⟩,by omega,by omega,λ_=>f j⟩}}
lemma HD{n:ℕ}{e:Z n}{l i q:Fin n}{b:L}{w:ℕ}(f:q≠l)(g:q≠i)(k:Av e q w)(c:b=Q->∀j,j≠l->j≠i->∀a,¬Ai (e j) K a):Gv b w:=by{have m:b=Q->w≠1/\w≠4:=λh=>JY k (c h q f g);obtain⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩:=k<;>simp[Gv]<;>cases h:b<;>simp_all}
lemma Dt{n:ℕ}{i:Z n}{o m q:Fin n}{b c:L}{g:ℕ}(l:q≠o)(k:q≠m)(r:Am i q g)(f:b=Q->∀j,j≠o->j≠m->∀a,¬Ai (i j) Q a)(e:c=Q->∀j,j≠o->j≠m->∀a,¬Ai (i j) K a):Da b c g:=by{have t:c=Q->g≠6/\g≠7/\g≠10:=λh=>(JZ r).1 (e h q l k);have s:b=Q->g≠1/\g≠4:=λh=>(JZ r).2 (f h q l k);obtain⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩:=r <;> cases b<;>cases c<;>simp_all [Da]}
lemma Fz{n:ℕ}{f:Z n}{c:VI n}(z:∀i u v,J c i u v->f i u v){s x:Fin n}{t:L}(y:t=Q->∀j,j≠s->j≠x->∀a,¬Ai (f j) K a)(P:Al (I f s)=Q\/Al (I f x)=Q\/∃g U,(∀m∈g,m∈c)/\H (J c) (K,D) g U/\U.1=Q):∃(l:Fin n)(r:ℕ),CR t (I f s) (I f x) r/\(r≠0->l≠s/\l≠x/\Av f l r)/\(r=2\/r=4->∃m∈c,m.tid=l/\m.l2=Q):=by{by_cases o:Al (I f s)=Q\/Al (I f x)=Q;{exact⟨s,0,Ae ⟨rfl,o⟩,λh=>Vx rfl h,by omega⟩};{obtain h|h|⟨g,U,k,R,G⟩:=P;exact Vx (Uf h) o;exact Vx (Ae h) o;{have b:∀i u v,J g i u v->f i u v:=λi u v h=>z i u v (Au k i u v h);have e:∀j,Al (I (J g) j)=Q->Al (I f j)=Q:=λj X=>by{simp only[Al,F,A9,or_eq_true,and_eq_true,AA]at X ⊢;exact X.imp (λh=>h.imp (b _ _ _) (b _ _ _)) (λ⟨S,h2⟩=>⟨b _ _ _ S,h2.imp (b _ _ _) (b _ _ _)⟩)};obtain(h0|S)|⟨q,w,O,A,hw⟩:=KI (Ap R) G s x;exact Vx (Uf (e s h0)) o;exact Vx (Ae (e x S)) o;{obtain⟨w',hw',hm'⟩:=Iu b hw;exact⟨q,w',Uf (HD O A hw' y),λ_=>⟨O,A,hw'⟩,λV=>by obtain⟨m,hm,ht,Y⟩:=hm' V;exact⟨m,k m hm,ht,Y⟩⟩}}}}
lemma CJ{m b:At}{o t:ℕ}{l:L}(c:o=2->l=Q)(i:F m 0 1=K)(j:F m 0 3=K)(v:CR l m b t):(A6 m b o t).ok=Q:=by{dsimp only[A6];by_cases f:F m 0 2=Q;{simp[f]};by_cases a:F b 0 2=Q;{simp[f,a]};by_cases e:F b 0 3=Q;{simp[f,a,e]};by_cases g:(F b 0 1&&F b 1 2)=Q;{simp[f,a,e,g]};by_cases k:(F b 0 1&&F b 1 3)=Q;{simp[f,a,e,g,k]};(have r:Al m=K:=by{simp only[Al,i,j,U3,U2];cases G:F m 0 2<;>simp_all});(have q:Al b=K:=by{simp only[Al];cases x:F b 0 2<;>cases y:F b 0 3<;>cases A:F b 0 1 <;> cases z:F b 1 2<;>cases w:F b 1 3<;>simp_all});have hvw':=C9 v r q;simp only[f,a,e,g,k];obtain⟨rfl,s⟩|rfl|rfl|⟨rfl,s⟩:=hvw';{have n:(o==2)=K:=by{cases h:(o==2);rfl;rw[c (Vp.mp h)]at s;exact Uk s};simp[n]};{simp};{simp};{have n:(o==2)=K:=by{cases h:(o==2);rfl;rw[c (Vp.mp h)]at s;exact Uk s};simp[n]}}
lemma BZ{y f:At}{s a:ℕ}{i:L}{m:L}{O twQs:ℕ}{o:L}(k:s=2->i=Q)(g:if !m then(F f 0 1=Q\/F f 0 3=Q)else(F f 1 0=Q\/F f 1 2=Q))(j:F f (if m then 3 else 2) 0=Q\/F f (if m then 3 else 2) 1=Q\/F y 3 1=Q\/a=2\/a=3\/(i=K/\(a=1\/a=4))):(AR y f s a m O twQs o).ok=Q:=by{dsimp only[AR];(have e:∀n tw10 r q,(if(q==!m)=Q then({ d:=n,sh:=K,twQs:=twQs,tw10:=tw10,freeOpp:=r,ok:=Q }:VM)else if(!m)=Q then if F f 0 1=Q then⟨n+1,K,twQs,tw10,r,Q⟩else if F f 0 3=Q then⟨n+1,Q,twQs,tw10,Q,Q⟩else AQ else if F f 1 0=Q then⟨n+1,K,twQs,tw10,r,Q⟩else if F f 1 2=Q then⟨n+1,Q,twQs,tw10,Q,Q⟩else AQ).ok=Q:=λn tw10 r q=>by{cases A:m<;>simp only[A,UX,UW,UV,↓reduceIte]at g ⊢<;>split_ifs<;>simp_all});have b:∀(c:L)(w x:VM),w.ok=Q->(c=K->x.ok=Q)->(if c=Q then w else x).ok=Q := λc w x t v=>by{cases c;exact v rfl;exact t};refine b _ _ _ (e ..) λt=>b _ _ _ (e ..) λv=>b _ _ _ (e ..) λP=>?_;have h10':a=2\/a=3\/(i=K/\(a=1\/a=4)):=by{obtain h|h|h|h:=j;exact Uk (t.symm.trans h);exact Uk (v.symm.trans h);exact Uk (P.symm.trans h);exact h};have l:a=1\/a=4->(s==2)=K:=λR=>by{cases G:(s==2);rfl;obtain h|h|⟨z,_⟩:=h10';omega;omega;rw[k (Vp.mp G)]at z;exact Uk z};obtain rfl|rfl|⟨_,rfl|rfl⟩:=h10'<;>(try rw[l (by omega)]) <;> simp only[Nat.reduceBEq,beq_self_eq_true,UV,↓reduceIte]<;>exact e ..}
lemma F0{b a e c:L}(h:(b||a||e||c)=Q):(!b&&!a&&!e&&!c)=K:=by{cases b<;>cases a<;>cases e<;>cases c<;>simp_all}
lemma EJ{e c b a:L}(h:(e||c||b||a)=Q)(f:e=K)(g:c=K):b=Q\/a=Q:=by{cases b<;>cases a<;>simp_all}
lemma KO{b a:L}(h:¬(b=K/\a=K)):b=Q\/a=Q:=by{cases b<;>cases a<;>simp_all}
lemma Hf{i:ℕ}{f a c b g e:L}(h:(f||a||c||b)=Q):(if(!f&&!a&&!c&&!b)=Q then AQ else if(e&&a)=Q then⟨1,Q,0,0,Q,Q⟩else if(e&&g&&c)=Q then⟨2,K,0,0,Q,Q⟩else if(e&&g&&b)=Q then⟨2,Q,0,0,Q,Q⟩else if f=Q then⟨1,K,0,0,K,Q⟩else if a=Q then⟨1,Q,0,0,Q,Q⟩else if b=Q then⟨i+1,Q,0,0,Q,Q⟩else if c=Q then⟨i+1,K,0,0,Q,Q⟩else AQ).ok=Q:=by{cases f<;>cases a<;>cases c<;>cases b<;>cases g<;>cases e<;>simp_all}
def D2{n:ℕ}(b:Z n)(a:VI n)(f c:Fin n)(g e:L):Prop:=(∃tr_a sa,(∀m∈tr_a,m∈a)/\H (J a) (K,D) tr_a sa/\sa.1=Q/\sa.2 c=e)\/(g=Q/\∃tr_a sa,(∀m∈tr_a,m∈a)/\H (J a) (K,D) tr_a sa/\sa.1=K/\sa.2 f=Q/\(e=K->¬b c Ac Ab->¬b c Ac Ui->¬b c Aa Ab->¬b c Aa Ui->sa.2 c=K\/∃tr_b sb,(∀m∈tr_b,m∈a)/\H (J a) (K,D) tr_b sb/\sb.1=Q/\sb.2 c=K))\/(e=K/\b c Aa Ab)\/(e=Q/\b c Ui Ac)\/(g=K\/b f Ab Ac\/b f Ab Aa)
def I1{n:ℕ}(a:Z n)(c:VI n)(h e:Fin n)(l j:L)(k i b:ℕ)(f g:L):Prop:=∃(q_10:Fin n)(q10k:ℕ)(q10h q10real:L),Da g f q10k/\(q10real=Q->q_10≠h/\q_10≠e/\Am a q_10 q10k)/\(q10real=K->q10k=2/\q10h=K)/\(q10h=Q->q10k=2/\q10real=Q/\a q_10 Ab Aa)/\(q10real=Q->q10k=2->q10h=K->¬a q_10 Ab Aa)/\(q10real=Q->(q10k=2\/q10k=4\/q10k=6\/q10k=8\/q10k=10)->∃m∈c,m.tid=q_10/\m.l2=Q)/\(∀p21 pS1,AI (I a h) l k (I a e) j i b (if q10real then q10k else 0) q10h p21 pS1=AI (I a h) l k (I a e) j i b q10k q10h p21 pS1/\(AI (I a h) l k (I a e) j i b q10k q10h p21 pS1).ok=Q/\(AI (I a h) l k (I a e) j i b 0 Q p21 pS1).ok=Q)
lemma E2{n:ℕ}{o:Z n}{k:VI n}(bp:∀i u v,J k i u v->o i u v){i0 Y:Fin n}(bW:i0≠Y){a0 a1:L}{c0 c1 O:ℕ}{ae af:L}(S:c0=2->ae=Q)(ay:c1=2->af=Q)(bf:Cb (I o i0) K a0=Q)(aX:Cb (I o Y) K a1=Q)(aT:∀j st,¬o j st st)(aK:ae=Q->∀j,j≠i0->j≠Y->∀a,¬Ai (o j) K a)(aQ:af=Q->∀j,j≠i0->j≠Y->∀a,¬Ai (o j) Q a)(bm:CR ae (I o i0) (I o Y) O)(a3:D2 o k i0 Y a0 a1):I1 o k i0 Y a0 a1 c0 c1 O ae af:=by{classical set f:=I o i0;set c:=I o Y;let qs:=A6 f c c0 O;have e:∀j u v,F (I o j) u v=K->¬o j (A9 u) (A9 v):=λj u v h hu => Uk ((AA.mpr hu).symm.trans h);have a7:∀{l:VI n},(∀m∈l,m∈k)->∀j u v,F (I o j) u v=K->¬J l j (A9 u) (A9 v):=λap j u v h hu=>e j u v h (bp j _ _ (Au ap j _ _ hu));have aq:∀(q:Fin n)(g:ℕ),q≠i0->q≠Y->Am o q g -> (g=2\/g=4\/g=6\/g=8\/g=10->∃m∈k,m.tid=q/\m.l2=Q) -> (∀x y,(AI f a0 c0 c a1 c1 O g (if g=2 then decide (o q Ab Aa)else K) x y).ok=Q /\ (AI f a0 c0 c a1 c1 O 0 Q x y).ok=Q)->I1 o k i0 Y a0 a1 c0 c1 O ae af:=λq g an ao am aV bx => ⟨q,g,if g=2 then decide (o q Ab Aa)else K,Q,Dt an ao am aQ aK,λ_=>⟨an,ao,am⟩,Uk,λhh=>by split_ifs at hh with h2;exact⟨h2,rfl,Vq hh⟩,λ_ h2 hf=>by simp only[h2,↓reduceIte,decide_eq_false_iff_not]at hf;exact hf,λ_=>aV,λx y=>⟨rfl,(bx x y).1,(bx x y).2⟩⟩;have A:(∀x y,AI f a0 c0 c a1 c1 O 0 K x y=AI f a0 c0 c a1 c1 O 2 K x y /\ (AI f a0 c0 c a1 c1 O 2 K x y).ok=Q /\ (AI f a0 c0 c a1 c1 O 0 Q x y).ok=Q)->I1 o k i0 Y a0 a1 c0 c1 O ae af:=λbx => ⟨i0,2,K,K,Ae (Uf rfl),Uk,λ_=>⟨rfl,rfl⟩,Uk,Uk,Uk,bx⟩;(have aR:∀{g:ℕ},7<=g->Da af ae g->((g==7||g==10)&&c0==2)=K:=λ{g} h7 X=>by{clear*- S h7 X;cases bM:(c0==2);simp;have:=S (Vp.mp bM);obtain⟨rfl,_⟩|rfl|rfl|⟨rfl,_⟩|rfl|⟨rfl,_⟩|⟨rfl,_⟩|rfl|rfl|⟨rfl,_⟩:=X<;>simp_all});(have a4:∀{g:ℕ},Da af ae g->(g==6&&c0==2)=K:=λ{g} X=>by{clear*- S X;cases bM:(c0==2);simp;have:=S (Vp.mp bM);obtain⟨rfl,_⟩|rfl|rfl|⟨rfl,_⟩|rfl|⟨rfl,_⟩|⟨rfl,_⟩|rfl|rfl|⟨rfl,_⟩:=X<;>simp_all});(have bt:∀{g:ℕ},Da af ae g->¬7<=g->(g==5||g==6)=K->g=2\/g=3\/(af=K/\(g=1\/g=4)):=λ{g} X ca bY=>by{clear*- X ca bY;obtain⟨rfl,_⟩|rfl|rfl|⟨rfl,_⟩|rfl|⟨rfl,_⟩|⟨rfl,_⟩|rfl|rfl|⟨rfl,_⟩:=X<;>simp_all});(have aU:o i0 Ui Ab\/o i0 Aa Ab->(!F f 2 0&&!F f 3 0)=K:=λh=>by{obtain h|h:=h<;>simp[f,F,A9,AA.mpr h]});have as:∀(q:Fin n)(g:ℕ)(X:Da af ae g)(l1:L)(bO:L->VM)(r7:VM)(bL:L),((g==5||g==6)=Q->bL=K/\(bO K).ok=Q)->r7.ok=Q->(if !l1 then F c 0 1=Q\/F c 0 3=Q else F c 1 0=Q\/F c 1 2=Q)->∀(d0 twQs:ℕ)(v1:L)(bI:VM),bI.ok=Q->(if(if g=2 then decide (o q Ab Aa)else K)=Q then bI else if(g==5||g==6)=Q then bO bL else if 7<=g then if((g==7||g==10)&&c0==2)=Q then AQ else r7 else AR f c c1 g l1 d0 twQs v1).ok=Q:=λq g X l1 bO r7 bL bG co bR d0 twQs v1 bI bZ=>by{by_cases bc:(if g=2 then decide (o q Ab Aa)else K)=Q;rw[Vu bc];exact bZ;rw[Vv bc];by_cases aw:(g==5||g==6)=Q;rw[Vu aw];obtain⟨hb,hr⟩:=bG aw;rwa[hb];rw[Vv aw];by_cases h7:7<=g;rw[Vu h7,Vv (by rw[aR h7 X];decide)];exact co;rw[Vv h7];exact BZ ay bR (Ae (Ae (Ae (bt X h7 (UT.mpr aw)))))};have aD:a0=Q->F f 0 1=K->F f 0 2=K->F f 0 3=K->F f 2 1=K->F f 3 1=K->(a1=K->F c 3 0=K/\F c 3 1=K/\F c 3 2=K/\F c 0 2=K/\(F c 0 1&&F c 1 2)=K/\(F c 0 3&&F f 2 0&&F c 1 2)=K/\(F c 0 3&&F f 3 0&&F c 1 2)=K)->(a1=Q->F c 2 0=K/\F c 2 1=K/\F c 2 3=K/\F c 0 3=K/\(F c 0 1&&F c 1 3)=K)->∃q g,q≠i0/\q≠Y/\Am o q g/\(g=2\/g=4\/g=6\/g=8\/g=10->∃m∈k,m.tid=q/\m.l2=Q)/\(g=5\/g=6->o Y (K,!a1) (K,a1)/\(o i0 Ui Ab\/o i0 Aa Ab)):=by{intro be s aa r R bl av aI;have aO:∃l sa,(∀m∈l,m∈k)/\H (J k) (K,D) l sa/\((sa.1=Q/\sa.2 Y=a1)\/(sa.1=K/\sa.2 i0=Q)):=by{obtain⟨l,sa,ap,hv,hs,a2⟩|⟨_,l,sa,ap,hv,hs,bH,_⟩|⟨hf,bj⟩|⟨ht,cp⟩|(bq|bJ|bc):=a3;exact⟨l,sa,ap,hv,Uf ⟨hs,a2⟩⟩;exact⟨l,sa,ap,hv,Ae ⟨hs,bH⟩⟩;exact Vx bj (e _ 3 0 (av hf).1);exact Vx cp (e _ 2 1 (aI ht).2.1);exact Uk (be.symm.trans bq);exact Vx bJ (e _ 0 1 s);exact Vx bc (e _ 0 3 r)};obtain⟨l,sa,G,ap,bi⟩:=aO;have U:∀i u v,J l i u v->o i u v:=λi u v h=>bp i u v (Au G i u v h);have P:=a7 G;have aF:∀j u v,J l j (A9 u) (A9 v)->F (I o j) u v=Q:=λj u v h=>AA.mpr (U j _ _ h);obtain⟨q,g,an,ao,am,bv⟩:=HT (Ap ap) bW bi (P i0 0 1 s) (P i0 0 2 aa) (P i0 0 3 r) (P i0 2 1 R) (P i0 3 1 bl) (λh=>by cases a1;exact P Y 3 0 (av rfl).1 h;exact P Y 2 0 (aI rfl).1 h) (λh=>by cases a1;exact P Y 3 1 (av rfl).2.1 h;exact P Y 2 1 (aI rfl).2.1 h) (λh=>by cases a1;exact P Y 3 2 (av rfl).2.2.1 h;exact aT Y Ui (U _ _ _ h)) (λh=>by cases a1;exact aT Y Aa (U _ _ _ h);exact P Y 2 3 (aI rfl).2.2.1 h) (λhf ⟨h1,h2⟩=>by have:=(av hf).2.2.2.2.1;simp[c,aF Y 0 1 h1,aF Y 1 2 h2]at this) (λhf ⟨h1,h2,h3⟩=>by have:=(av hf).2.2.2.2.2.1;simp[f,c,aF Y 0 3 h1,aF i0 2 0 h2,aF Y 1 2 h3]at this) (λhf ⟨h1,h2,h3⟩=>by have:=(av hf).2.2.2.2.2.2;simp[f,c,aF Y 0 3 h1,aF i0 3 0 h2,aF Y 1 2 h3]at this) (λht ⟨h1,h2⟩=>by have:=(aI ht).2.2.2.2;simp[c,aF Y 0 1 h1,aF Y 1 3 h2]at this) (λhf=>P Y 0 2 (av hf).2.2.2.1) (λht=>P Y 0 3 (aI ht).2.2.2.1);obtain⟨qk',hwk',_,bK,hm'⟩:=He U am;exact⟨q,qk',an,ao,hwk',λh=>by obtain⟨m,hm,ht,hl⟩:=hm' h;exact⟨m,G m hm,ht,hl⟩,λh=>by obtain⟨h1,h2 | h2⟩:=bv (bK h);exact⟨U _ _ _ h1,Uf (U _ _ _ h2)⟩;exact⟨U _ _ _ h1,Ae (U _ _ _ h2)⟩⟩};(cases be:a0<;>cases bw:a1);{subst be bw;exact A λ_ _=>⟨rfl,rfl,rfl⟩};{subst be bw;exact A λ_ _=>⟨rfl,Hf aX,Hf aX⟩};({subst be bw;have bT:(!F f 0 1&&!F f 0 3&&!F f 2 1&&!F f 2 3)=K:=F0 bf;by_cases ad:F f 0 1=Q\/F f 0 3=Q\/qs.l1=K\/F c 3 2=Q\/F c 3 0=Q;({refine A λx y=>?_;(have aZ:∀aN aL aW bd,AI f Q c0 c K c1 O aN aL x y=AI f Q c0 c K c1 O aW bd x y/\(AI f Q c0 c K c1 O aN aL x y).ok=Q:=λaN aL aW bd=>by{dsimp only[AI,Cp];rw[bT];simp only[UV,↓reduceIte];(cases h4:F f 0 1;swap;{simp only[↓reduceIte];exact⟨trivial,by split_ifs<;>rfl⟩});(cases h5:F f 0 3;swap;{simp only[UV,↓reduceIte];exact⟨trivial,by split_ifs<;>rfl⟩});have au:qs.ok=Q:=CJ S h4 h5 bm;(have aY:(!(((!qs.l1&&x||qs.l1&&!F c 3 2&&!F c 3 0)&&F f 2 1)||F f 2 3||F f 2 1))=K:=by{obtain h|h:=EJ bf h4 h5<;>simp[h]});simp only[h4,h5,au,aY,qs,U4,UW,UV,↓reduceIte]at ad ⊢;by_cases h2:(y&&F f 0 2&&F f 2 1)=Q;{simp[h2]};by_cases h3:(y&&F f 0 2&&F f 2 3)=Q;{simp[h2,h3]};simp only[h2,h3];obtain h|h|a2|cl|bj:=ad;cases h;cases h;simp[a2];({cases hl:qs.l1;simp;simp only[UW,UV,↓reduceIte,Bo,cl];split_ifs<;>simp});{cases hl:qs.l1;simp;simp only[UW,UV,↓reduceIte,Bo,bj];split_ifs<;>simp}});exact⟨(aZ 0 K 2 K).1,(aZ 2 K 0 K).2,(aZ 0 Q 2 K).2⟩});{push Not at ad;have s:=UT.mpr ad.1;have r:=UT.mpr ad.2.1;have aB:=US ad.2.2.1;have aA:=UT.mpr ad.2.2.2.1;have ah:=UT.mpr ad.2.2.2.2;have aa:F f 0 2=K:=by{cases h:F f 0 2;rfl;simp[qs,A6,h]at aB};have bB:F c 0 2=K:=by{cases h:F c 0 2;rfl;simp[qs,A6,aa,h]at aB};have au:qs.ok=Q:=CJ S s r bm;have a8:=EJ bf s r;(have w:∀g qh x y,AI f Q c0 c K c1 O g qh x y=Bo f c c0 c1 g qh qs (if F f 2 1=Q then K else F f 2 3):=λg qh x y=>by{dsimp only[AI,Cp];simp only[s,aa,r,aB,aA,ah,au,qs,U4,U3,UW,UX,U0,U1,UV,↓reduceIte];obtain h|h:=a8<;>simp[h]});by_cases t:F c 1 0=K/\F c 1 2=K;({have aO:∃l sa,(∀m∈l,m∈k)/\H (J k) (K,D) l sa/\(sa.1=Q\/sa.2 i0=Q)/\sa.2 Y=K:=by{obtain⟨l,sa,ap,hv,hs,a2⟩|⟨_,l,sa,ap,hv,_,bH,aY⟩|⟨_,bj⟩|⟨ha1',_⟩|(bq|bJ|bc):=a3;exact⟨l,sa,ap,hv,Uf hs,a2⟩;exact(aY rfl (e _ 1 0 t.1) (e _ 1 2 t.2) (e _ 3 0 ah) (e _ 3 2 aA)).elim (λa2=>⟨l,sa,ap,hv,Ae bH,a2⟩) (λ⟨bU,sb,ck,cf,ci,cn⟩=>⟨bU,sb,ck,cf,Uf ci,cn⟩);exact Vx bj (e _ 3 0 ah);exact Uk ha1';exact Uk bq;exact Vx bJ (e _ 0 1 s);exact Vx bc (e _ 0 3 r)};obtain⟨l,sa,G,ap,bi⟩:=aO;have P:=a7 G;obtain⟨q,cv,an,ao,bF,b7⟩:=Hz (Ap ap) bW bi (P i0 0 1 s) (P i0 0 2 aa) (P i0 0 3 r) (P Y 0 2 bB) (P Y 1 0 t.1) (P Y 1 2 t.2) (P Y 3 0 ah) (P Y 3 2 aA);obtain⟨g,am,hge7',_,hm'⟩:=He (λi u v h=>bp i u v (Au G i u v h)) b7;have bA:=hge7' bF;have X:=Dt an ao am aQ aK;have bN:(g==5||g==6)=K:=by{cases h':(g==5||g==6);rfl;simp only[or_eq_true,Vp]at h';omega};refine aq q g an ao am (λh=>by obtain⟨m,hm,ht,hl⟩:=hm' (by omega);exact⟨m,G m hm,ht,hl⟩) λ_ _=>?_;rw[w,w];simp only[show g≠2 by omega,↓reduceIte,Bo,aA,ah,t.1,t.2,UV,U4];cases(if F f 2 1=Q then K else F f 2 3)<;>simp[bN,bA,aR bA X]});{have z:=KO t;by_cases aJ:F f 2 1=Q\/F f 2 3=K\/(F c 0 1&&F c 1 2)=Q \/ (F c 0 3&&F f 2 0&&F c 1 2)=Q\/(F c 0 3&&F f 3 0&&F c 1 2)=Q \/ F c 3 1=Q\/F f 3 1=Q;({refine A λ_ _=>?_;rw[w,w,w];cases R:F f 2 1;{have ar:F f 2 3=Q:=a8.elim (λh=>Uk (R.symm.trans h)) id;simp only[ar,UV,↓reduceIte,Bo,aA,ah,UW];by_cases b1:(F c 0 1&&F c 1 2)=Q;{simp[b1]};by_cases b2:(F c 0 3&&F f 2 0&&F c 1 2)=Q;{simp[b1,b2]};by_cases b3:(F c 0 3&&F f 3 0&&F c 1 2)=Q;{simp[b1,b2,b3]};simp only[b1,b2,b3];obtain h|h|h|h|h|h|h:=aJ;exact Uk (R.symm.trans h);exact Uk (ar.symm.trans h);exact Vx h b1;exact Vx h b2;exact Vx h b3;{exact⟨by dsimp only[AR];simp[ah,h],BZ ay (by simpa using z) (Ae (Uf (by simpa using h))),by simp⟩};{exact⟨by dsimp only[AR];simp[ah,h],BZ ay (by simpa using z) (Ae (Ae (Uf h))),by simp⟩}};{simp only[↓reduceIte,Bo,UX];obtain h|h:=z;simp[h];cases F c 1 0<;>simp[h]}});{push Not at aJ;have R:=UT.mpr aJ.1;have ar:=US aJ.2.1;have bD:=UT.mpr aJ.2.2.1;have bu:=UT.mpr aJ.2.2.2.1;have bk:=UT.mpr aJ.2.2.2.2.1;obtain⟨q,g,an,ao,am,aV,bv⟩:=aD rfl s aa r R (UT.mpr aJ.2.2.2.2.2.2) (λ_=>⟨ah,UT.mpr aJ.2.2.2.2.2.1,aA,bB,bD,bu,bk⟩) Uk;have X:=Dt an ao am aQ aK;refine aq q g an ao am aV λ_ _=>?_;rw[w,w];simp only[R,ar,UV,↓reduceIte,Bo,aA,ah,bD,bu,bk,UW];exact⟨as q g X Q (λb=>if b=Q then AQ else _) _ _ (λaw=>by{obtain⟨ce,aM⟩:=bv (by simpa[or_eq_true,Vp]using aw);have h10':F c 1 0=Q:=by{simpa[c,F,A9,AA]using ce};exact⟨by simp[h10',aU aM,a4 X],rfl⟩}) rfl (by simpa using z) _ _ _ _ rfl,trivial⟩}}}});{subst be bw;have bs:=F0 bf;have bn:=F0 aX;by_cases aC:F f 0 1=K/\F f 0 3=K/\F c 0 3=K /\ F c 2 3=K/\F c 2 1=K/\F f 0 2=K/\F f 2 1=K /\ (F c 0 1&&F c 1 3)=K/\F c 2 0=K/\F f 3 1=K/\qs.l1=K/\Al c=Q;{obtain⟨s,r,ag,ac,ab,aa,R,a5,b4,bl,aB,br⟩:=aC;have V:F c 0 1=Q:=by{cases h':F c 0 1;simp[Cb,h',ag,ab,ac]at aX;rfl};have ar:F f 2 3=Q:=by{cases h':F f 2 3;simp[Cb,s,r,R,h']at bf;rfl};have au:qs.ok=Q:=CJ S s r bm;obtain⟨q,g,an,ao,am,aV,bv⟩:=aD rfl s aa r R bl Uk (λ_=>⟨b4,ab,ac,ag,a5⟩);have X:=Dt an ao am aQ aK;refine aq q g an ao am aV λx y=>?_;have aS:∀qk' qh',AI f Q c0 c Q c1 O qk' qh' x y=Bz f c c0 c1 qk' qh' qs Q:=λqk' qh'=>by{dsimp only[AI,Cq,BW];rw[bs,bn];simp only[s,r,ag,ac,ab,aa,R,ar,V,aB,br,au,qs,U4,U3,UW,UX,U2,U1,U0,UV,↓reduceIte]};have bX:F c 1 3=K:=by{simpa[V]using a5};rw[aS,aS];simp only[Bz,ac,ab,bX,V,UW,U0,UZ,U1,UV,↓reduceIte];exact⟨as q g X K (λb=>if b=Q then AQ else _) _ _ (λaw=>by{obtain⟨_,aM⟩:=bv (by simpa[or_eq_true,Vp]using aw);exact⟨by simp[aU aM,a4 X],rfl⟩}) rfl (by simpa using Uf V) _ _ _ _ rfl,trivial⟩};{refine A λx y=>?_;(have aP:∀aN aL aW bd,(aN=0\/aN=2)->(aW=0\/aW=2)->(aL=K->bd=K->AI f Q c0 c Q c1 O aN aL x y=AI f Q c0 c Q c1 O aW bd x y)/\(AI f Q c0 c Q c1 O aN aL x y).ok=Q:=λaN aL aW bd bC b0=>by{dsimp only[AI,Cq];rw[bs,bn];simp only[UV,↓reduceIte];cases s:F f 0 1;swap;({simp only[↓reduceIte];refine⟨λ_ _=>trivial,?_⟩;(cases V:F c 0 1<;>cases ag:F c 0 3);({obtain h|h:=EJ aX V ag<;>simp[h]<;>split_ifs<;>rfl});all_goals simp;try split_ifs<;>rfl});cases r:F f 0 3;swap;({simp only[UV,↓reduceIte];refine⟨λ_ _=>trivial,?_⟩;(cases V:F c 0 1<;>cases ac:F c 2 3<;>cases ab:F c 2 1);({have ag:F c 0 3=Q:=by{cases h':F c 0 3;simp[Cb,V,h',ab,ac]at aX;rfl};simp[ag];split_ifs<;>rfl});all_goals simp});have ax:=(EJ bf s r).symm;cases ag:F c 0 3;swap;({simp only[UV,U4,U3,U0,↓reduceIte];obtain h | h:=ax<;>simp only[h,↓reduceIte];exact⟨λ_ _=>trivial,trivial⟩;exact⟨λ_ _=>trivial,by split_ifs<;>rfl⟩});have au:(A6 f c c0 O).ok=Q:=CJ S s r bm;simp only[UV,U4,U3,↓reduceIte,BW];by_cases a9:(F c 0 1&&(F f 0 2||(!Al c&&(O !=0))))=Q;({simp only[a9,au,UW,UV,↓reduceIte];exact⟨λ_ _=>trivial,by obtain h | h:=ax<;>simp[h]<;>split_ifs<;>rfl⟩});simp only[a9,au,UW,UV,↓reduceIte];by_cases bo:(!qs.l1&&(!F f 2 3||x)&&F f 2 1&&F c 2 3)=Q;{simp[qs,bo]};(have ba:(!(((!qs.l1&&!F c 2 3&&!F c 2 1||qs.l1&&x)&&F f 2 1)||F f 2 3||F f 2 1))=K:=by{obtain h|h:=ax<;>simp[h]});simp only[bo,ba,qs,UV,↓reduceIte];cases aB:qs.l1;swap;{simp};simp only[UV,↓reduceIte];(cases ac:F c 2 3<;>cases ab:F c 2 1);({have V:F c 0 1=Q:=by{cases h':F c 0 1;simp[Cb,h',ag,ab,ac]at aX;rfl};cases R:F f 2 1;swap;{simp only[Bz,V,UX,UZ,Bool.true_or,↓reduceIte];exact⟨λ_ _=>trivial,trivial⟩};have ar:F f 2 3=Q:=ax.elim id (λh=>Uk (R.symm.trans h));have aa:F f 0 2=K:=by{cases h':F f 0 2;rfl;simp[V,h']at a9};(have br:Al c=Q:=by{cases h':Al c;swap;rfl;(have bV:(O !=0)=Q:=by{obtain⟨rfl,_⟩|rfl|rfl|⟨rfl,_⟩:=C9 bm (by simp[Al,s,aa,r]) h'<;>decide});simp[V,h',bV]at a9});simp only[ar,U4,UV,↓reduceIte,Bz,ac,ab,V,UW,U0,UZ];cases a5:F c 1 3;swap;{simp};have ai:F c 2 0=Q\/F f 3 1=Q:=by{by_contra h;push Not at h;exact aC ⟨s,r,ag,ac,ab,aa,R,by simp[a5],UT.mpr h.1,UT.mpr h.2,aB,br⟩};simp only[UV,↓reduceIte];(have ha:∀g,AR f c c1 g K (qs.d+1) qs.twQs Q=AR f c c1 0 K (qs.d+1) qs.twQs Q /\ (AR f c c1 g K (qs.d+1) qs.twQs Q).ok=Q:=λg => ⟨by dsimp only[AR];obtain h|h:=ai<;>simp[h],BZ ay (by simpa using Uf V) (ai.elim (λh=>Uf (by simpa using h)) (λh=>Ae (Ae (Uf h))))⟩);refine⟨λh1 h2=>?_,?_⟩;({subst h1 h2;obtain rfl|rfl:=bC<;>obtain rfl|rfl:=b0 <;> simp only[UV,↓reduceIte]<;>first|rfl|exact(ha 2).1.symm|exact(ha 2).1});{cases aL;obtain rfl|rfl:=bC<;>simp only[UV,↓reduceIte];exact(ha 0).2;exact(ha 2).2;rfl}});all_goals (cases F f 2 3<;>simp only[Bz,ac,ab,UW,UX,U3,U4,UV,↓reduceIte] <;> exact⟨λ_ _=>trivial,by split_ifs<;>rfl⟩)});exact⟨(aP 0 K 2 K (Uf rfl) (Ae rfl)).1 rfl rfl,(aP 2 K 0 K (Ae rfl) (Uf rfl)).2,(aP 0 Q 0 K (Uf rfl) (Uf rfl)).2⟩}}}
lemma Part5.iff_A0{n:ℕ}{a:Z n}{b:Ub n}{c e:Ua n}(f:VK a b c e){j:Fin n}(g:j∈b):j∈f.A0↔c j≠e j/\Ar a j (c j) (e j)/\¬a j (Q,c j) (K,e j):=by{rw[f.mem_A0];simp only[Ar,g,true_and];tauto}
lemma Part5.iff_B0{n:ℕ}{a:Z n}{b:Ub n}{c e:Ua n}(f:VK a b c e){j:Fin n}(g:j∈b):j∈f.B0↔c j≠e j/\Ay a j (c j) (e j)/\¬a j (K,c j) (Q,e j):=by{rw[f.mem_B0];simp only[Ay,g,true_and];tauto}
lemma Part5.mem_Am{n:ℕ}{b:Z n}{a:Ub n}{e f:Ua n}(c:VK b a e f)(j:Fin n):j∈c.A0∪c.AB↔j∈a/\e j≠f j/\Ar b j (e j) (f j):=by{simp only[mem_union,c.mem_A0,c.mem_AB,Ar];tauto}
lemma Part5.mem_Bm{n:ℕ}{b:Z n}{a:Ub n}{e f:Ua n}(c:VK b a e f)(j:Fin n):j∈c.B0∪c.AB↔j∈a/\e j≠f j/\Ay b j (e j) (f j):=by{simp only[mem_union,c.mem_B0,c.mem_AB,Ay];tauto}
lemma Part5.iff_Am{n:ℕ}{b:Z n}{a:Ub n}{e f:Ua n}(c:VK b a e f){j:Fin n}(g:j∈a):j∈c.A0∪c.AB↔e j≠f j/\Ar b j (e j) (f j):=by{rw[c.mem_Am,and_iff_right g]}
lemma Part5.iff_Bm{n:ℕ}{b:Z n}{a:Ub n}{e f:Ua n}(c:VK b a e f){j:Fin n}(g:j∈a):j∈c.B0∪c.AB↔e j≠f j/\Ay b j (e j) (f j):=by{rw[c.mem_Bm,and_iff_right g]}
lemma Part5.of_A0{n:ℕ}{b:Z n}{a:Ub n}{f g:Ua n}
 (c:VK b a f g) {j:Fin n} (h:j∈c.A0):j∈a/\f j≠g j/\Ar b j (f j) (g j) :=
 let e:=((c.mem_A0 j).mp h).1;⟨e,(c.iff_A0 e).mp h |>.1,((c.iff_A0 e).mp h).2.1⟩
lemma Part5.of_B0{n:ℕ}{b:Z n}{a:Ub n}{f g:Ua n}
 (c:VK b a f g) {j:Fin n} (h:j∈c.B0):j∈a/\f j≠g j/\Ay b j (f j) (g j) :=
 let e:=((c.mem_B0 j).mp h).1;⟨e,(c.iff_B0 e).mp h |>.1,((c.iff_B0 e).mp h).2.1⟩
lemma Part5.of_Am{n:ℕ}{b:Z n}{a:Ub n}{e f:Ua n}(c:VK b a e f){j:Fin n}(h:j∈c.A0∪c.AB):j∈a/\e j≠f j/\Ar b j (e j) (f j):=(c.mem_Am j).mp h
lemma Part5.of_Bm{n:ℕ}{b:Z n}{a:Ub n}{e f:Ua n}(c:VK b a e f){j:Fin n}(h:j∈c.B0∪c.AB):j∈a/\e j≠f j/\Ay b j (e j) (f j):=(c.mem_Bm j).mp h
lemma Part5.sub_A0{n:ℕ}{c:Z n}{a:Ub n}{e f:Ua n}(b:VK c a e f):b.A0⊆a.filter (λi=>decide (e i≠f i)):=λ_ h=>Ul.mpr ⟨(b.of_A0 h).1,Vr (b.of_A0 h).2.1⟩
lemma Part5.sub_B0{n:ℕ}{c:Z n}{a:Ub n}{e f:Ua n}(b:VK c a e f):b.B0⊆a.filter (λi=>decide (e i≠f i)):=λ_ h=>Ul.mpr ⟨(b.of_B0 h).1,Vr (b.of_B0 h).2.1⟩
lemma Part5.sub_Am{n:ℕ}{c:Z n}{a:Ub n}{e f:Ua n}(b:VK c a e f):b.A0∪b.AB⊆a.filter (λi=>decide (e i≠f i)):=λ_ h=>Ul.mpr ⟨(b.of_Am h).1,Vr (b.of_Am h).2.1⟩
lemma Part5.sub_Bm{n:ℕ}{c:Z n}{a:Ub n}{e f:Ua n}(b:VK c a e f):b.B0∪b.AB⊆a.filter (λi=>decide (e i≠f i)):=λ_ h=>Ul.mpr ⟨(b.of_Bm h).1,Vr (b.of_Bm h).2.1⟩
lemma En{n:ℕ}{i:Z n}{e:Ub n}{m r l:Ua n}
 {v k:Ug (Fin n)} {w1 w3:ℕ}
 (a:VK i e (D) l) (b:VK i e m r)
 (g:∀j∈e,T j≠v->m j=K) (f:∀j∈e,T j≠k->r j=l j)
 (x:∀q,v=T q->m q=Q) (y:∀q,k=T q->r q=!l q)
 (s:w1=0->∀q,v=T q->q∉b.B0/\q∉a.A0∪a.AB)
 (o:w3=0->∀q,k=T q->q∉b.B0/\q∉a.A0∪a.AB) :
 (b.B0.card:ℤ)-((b.A0∪b.AB).card:ℤ) <=
  (a.B0.card:ℤ)-((a.A0∪a.AB).card:ℤ)+(w1:ℤ)+(w3:ℤ) :=
 Fq a.sub_Am b.sub_B0 g f x y
  (λj c t w=>by rw[b.iff_Am c,a.iff_Am c,g j c t,f j c w])
  (λj c t w=>by rw[b.iff_B0 c,a.iff_B0 c,g j c t,f j c w])
  (λ_ h=>(b.of_Am h).1) (λ_ h=>(a.of_B0 h).1) s o
lemma Eo{n:ℕ}{i:Z n}{e:Ub n}{m r l:Ua n}
 {v k:Ug (Fin n)} {w1 w3:ℕ}
 (a:VK i e (D) l) (b:VK i e m r)
 (g:∀j∈e,T j≠v->m j=K) (f:∀j∈e,T j≠k->r j=l j)
 (x:∀q,v=T q->m q=Q) (y:∀q,k=T q->r q=!l q)
 (s:w1=0->∀q,v=T q->q∉b.A0/\q∉a.B0∪a.AB)
 (o:w3=0->∀q,k=T q->q∉b.A0/\q∉a.B0∪a.AB) :
 (b.A0.card:ℤ)-((b.B0∪b.AB).card:ℤ) <=
  (a.A0.card:ℤ)-((a.B0∪a.AB).card:ℤ)+(w1:ℤ)+(w3:ℤ) :=
 Fq a.sub_Bm b.sub_A0 g f x y
  (λj c t w=>by rw[b.iff_Bm c,a.iff_Bm c,g j c t,f j c w])
  (λj c t w=>by rw[b.iff_A0 c,a.iff_A0 c,g j c t,f j c w])
  (λ_ h=>(b.of_Bm h).1) (λ_ h=>(a.of_A0 h).1) s o
lemma Jg{n:ℕ}(hn:5<=n){P:Z n}{s0 t:Uh n}{tr:VI n}(z:An P s0 t tr)(az:s0.1=K)(aa:s0.2=D){m:M3C}{c0 c1:ℕ}{A y:Fin n}(ax:A≠y){a0 a1:L}(aE:c0=1\/c0=2)(aF:c1=1\/c1=2)(hv:CQ m c0 c1 a0 a1 (t.2 A) (t.2 y) (I (J tr) A) (I (J tr) y))(aj:∀j,j≠A->j≠y->∀d,¬Af (J tr j) d)(s:VK (J tr) ((univ.erase A).erase y) (D) t.2):let e0:=I (J tr) A;let e1:=I (J tr) y;let S:=match m with|.m6=>Q | _=>K;let R:=match m with|.m7=>Q | _=>K;let g:=if S then e0 else e1;let G:=if S then t.2 A else t.2 y;let v:ℤ := (if S then 0 else if c0=1 then 1 else 0)+(Cc g G).toNat-(if Cd g G&&!F g 0 3 then 1 else 0);let f:=if R then e1 else e0;let w:=if R then t.2 y else t.2 A;let r:ℤ := (if R then 0 else if c1=1 then 1 else t.1.toNat)+(Cd f w).toNat-(if Cc f w&&!F f 2 1 then 1 else 0);tr.length<=3*n\/((s.B0.card:ℤ)-((s.A0∪s.AB).card:ℤ)<=v/\(s.A0.card:ℤ)-((s.B0∪s.AB).card:ℤ)<=r):=by{classical intro e0 e1 S R g G v f w r;let c:=J tr;let W2:=(univ.erase A).erase y;(have o:∀(p q:Fin n),p≠q->(univ.erase p).erase q=W2->∃a:VK c (univ.erase p) (D) t.2,(a.B0.card:ℤ)-((a.A0∪a.AB).card:ℤ)=(s.B0.card:ℤ)-((s.A0∪s.AB).card:ℤ)-(Cc (I c q) (t.2 q)).toNat+(if Cd (I c q) (t.2 q)&&!F (I c q) 0 3 then 1 else 0)/\(a.A0.card:ℤ)-((a.B0∪a.AB).card:ℤ)=(s.A0.card:ℤ)-((s.B0∪s.AB).card:ℤ)-(Cd (I c q) (t.2 q)).toNat+(if Cc (I c q) (t.2 q)&&!F (I c q) 2 1 then 1 else 0):=by{intro p q aQ ag;obtain⟨a⟩:=F8 (P:=c) (univ.erase p) (D) t.2 (λj _ hne'=>by simpa[aa]using AV z.1 (i:=j) (by simpa[aa]using hne'));(have k:∀(am ak:Ub n)(al:Fin n->Prop)(b:L),(∀x,x∈am↔x∈univ.erase p/\al x)->(∀x,x∈ak↔x∈W2/\al x)->(al q↔b=Q)->(am.card:ℤ)=(ak.card:ℤ)+(if b=Q then 1 else 0):=λam ak al b hX hY hb=>by{have aL:q∉ak:=λh=>by{have:=((hY q).mp h).1;rw[<-ag]at this;exact(Um.mp this).1 rfl};cases aG:b;({have aB:¬al q:=λh=>Uk ((hb.mp h).symm.trans aG);rw[show am=ak by ext x;by_cases aA:x=q<;>simp[hX,hY,<-ag,aA,aB]];simp});{have aB:al q:=hb.mpr aG;rw[show am=insert q ak by ext x;by_cases aA:x=q<;>simp[hX,hY,<-ag,aA,aB,aQ.symm],UD aL];simp}});have O:c q Ab Ac↔F (I c q) 0 1=Q:=AA.symm;have U:c q Ui Aa↔F (I c q) 2 3=Q:=AA.symm;have ab:c q Ab Aa↔F (I c q) 0 3=Q:=AA.symm;have Y:c q Ui Ac↔F (I c q) 2 1=Q:=AA.symm;have aM:=k a.A0 s.A0 _ (Cc (I c q) (t.2 q)&&!F (I c q) 2 1) a.mem_A0 s.mem_A0 (by clear*- O U ab Y;cases t.2 q;simp[Cc];simp[Cc,O,U,ab,Y];tauto);have aT:=k a.B0 s.B0 _ (Cd (I c q) (t.2 q)&&!F (I c q) 0 3) a.mem_B0 s.mem_B0 (by clear*- O U ab Y;cases t.2 q;simp[Cd];simp[Cd,O,U,ab,Y];tauto);have aW:=k (a.A0∪a.AB) (s.A0∪s.AB) (λx=>K≠t.2 x/\Ar c x K (t.2 x)) (Cc (I c q) (t.2 q)) a.mem_Am s.mem_Am (by clear*- O U ab;cases t.2 q;simp[Cc];simp[Cc,Ar,O,U,ab];tauto);have aO:=k (a.B0∪a.AB) (s.B0∪s.AB) (λx=>K≠t.2 x/\Ay c x K (t.2 x)) (Cd (I c q) (t.2 q)) a.mem_Bm s.mem_Bm (by clear*- O U Y;cases t.2 q;simp[Cd];simp[Cd,Ay,O,U,Y];tauto);exact⟨a,by rw[aT,aW];cases Cc (I c q) (t.2 q)<;>simp<;>omega,by rw[aM,aO];cases Cd (I c q) (t.2 q)<;>simp<;>omega⟩});have ac:Ak (c A) K a0:=aE.elim (λh=>Uf ((BY A K a0).mp (hv.2.2.2.2.2.2.2.1 h))) (λh=>(hv.2.2.2.2.2.2.2.2.1 h).2.elim (λx=>Ae (Uf ((EA A K a0).mp x))) (λx=>Ae (Ae ((EB A K a0).mp x))));have ad:Ak (c y) Q a1:=aF.elim (λh=>Uf ((BY y Q a1).mp (hv.2.2.2.2.2.2.2.2.2.1 h))) (λh=>(hv.2.2.2.2.2.2.2.2.2.2.1 h).2.elim (λx=>Ae (Uf ((EA y Q a1).mp x))) (λx=>Ae (Ae ((EB y Q a1).mp x))));have e:(m≠.m6->∀j,¬Af (c j) K)/\(m≠.m7->∀j,¬Af (c j) Q)/\(m=.m6->Af (c y) K)/\(m=.m7->Af (c A) Q):=by{have af:∀j d,Ch (I c j) d=K->¬Af (c j) d:=λj d h hp=>Uk (h.symm.trans ((Fg j d).mpr hp));have aw:∀d,¬Af (c A) d->¬Af (c y) d->∀j,¬Af (c j) d:=λd h0 h1 j=>by{by_cases aD:j=A;subst aD;exact h0;by_cases aC:j=y;subst aC;exact h1;exact aj j aD aC d};obtain⟨_,_,_,_,_,_,_,_,_,_,_,X⟩:=hv;cases m with| m6=>{exact⟨λh=>Vx rfl h,λ_=>aw Q (af A Q X.2.1) (af y Q X.2.2.1),λ_=>(Fg y K).mp X.2.2.2.1,M3C.noConfusion⟩} | m7=>{exact⟨λ_=>aw K (af A K X.2.2.1) (af y K X.1),λh=>Vx rfl h,M3C.noConfusion,λ_=>(Fg A Q).mp X.2.2.2.1⟩} | _=>{exact⟨λ_=>aw K (af A K X.1) (af y K X.2.2.1),λ_=>aw Q (af A Q X.2.1) (af y Q X.2.2.2.1),M3C.noConfusion,M3C.noConfusion⟩}};have ah:(univ.erase y).erase A=W2:=Finset.erase_right_comm;(have aP:tr.length<=3*n\/(s.B0.card:ℤ)-((s.A0∪s.AB).card:ℤ)<=v:=by{by_cases V:(s.B0.card:ℤ)-((s.A0∪s.AB).card:ℤ)<=v;exact Ae V;left;by_cases au:m=.m6;{have ai:S=Q:=by{simp[S,au]};obtain⟨a,l,_⟩:=o y A ax.symm ah;exact EM hn z aa (e.2.2.1 au) (Uf ⟨a1,ad⟩) (Ae ⟨a1,ad⟩) a.d01 (Uy.mpr ⟨a.d0A,a.d0AB⟩) a.d0B (Uy.mpr ⟨a.d1A,a.d1AB⟩) a.d1B (Uz.mpr ⟨a.dAB0,a.dBAB.symm⟩) a.hOeq_Am a.eS0 a.eS1 a.eAm a.eB0 (Ae ⟨by dsimp only[c]at l;simp only[v,ai,g,G,e0,e1,↓reduceIte]at V;omega,a1,ad⟩)};{(have ai:S=K:=by{cases hm:m<;>simp[S]at au ⊢});obtain⟨a,l,_⟩:=o A y ax rfl;exact HF hn z az aa (e.1 au) a <| aE.imp (λh=>⟨(BY A K a0).mp (hv.2.2.2.2.2.2.2.1 h),by subst h;dsimp only[c]at l;simp only[v,ai,g,G,e0,e1,UV,↓reduceIte]at V;omega⟩) (λh=>⟨(hv.2.2.2.2.2.2.2.2.1 h).2.imp (EA A K a0).mp (EB A K a0).mp,by subst h;dsimp only[c]at l;simp only[v,ai,g,G,e0,e1,UV,↓reduceIte]at V;omega⟩)}});(have ao:tr.length<=3*n\/(s.A0.card:ℤ)-((s.B0∪s.AB).card:ℤ)<=r:=by{by_cases V:(s.A0.card:ℤ)-((s.B0∪s.AB).card:ℤ)<=r;exact Ae V;left;by_cases ay:m=.m7;{have ae:R=Q:=by{simp[R,ay]};obtain⟨a,_,l⟩:=o A y ax rfl;exact Df hn z aa (e.2.2.2 ay) (Uf ⟨a0,ac⟩) (Uf ⟨a0,ac⟩) a.d01 a.d0A (Uy.mpr ⟨a.d0B,a.d0AB⟩) a.d1A (Uy.mpr ⟨a.d1B,a.d1AB⟩) (Uy.mpr ⟨a.dAB0,a.dAAB⟩) a.hOeq_Bm a.eS0 a.eS1 a.eA0 a.eBm (Ae ⟨by dsimp only[c]at l;simp only[r,ae,f,w,e0,e1,↓reduceIte]at V;omega,a0,ac⟩)};{(have ae:R=K:=by{cases hm:m<;>simp[R]at ay ⊢});obtain⟨a,_,l⟩:=o y A ax.symm ah;exact ED hn z az aa (e.2.1 ay) a <| aF.imp (λh=>⟨(BY y Q a1).mp (hv.2.2.2.2.2.2.2.2.2.1 h),by subst h;dsimp only[c]at l;simp only[r,ae,f,w,e0,e1,UV,↓reduceIte]at V;omega⟩) (λh=>⟨(hv.2.2.2.2.2.2.2.2.2.2.1 h).2.imp (EA y Q a1).mp (EB y Q a1).mp,by{subst h;cases aH:t.1;{exact Uf ⟨rfl,by dsimp only[c]at l;simp only[r,ae,f,w,e0,e1,aH,UV,↓reduceIte,toNat_false]at V;omega⟩};{exact Ae (by dsimp only[c]at l;simp only[r,ae,f,w,e0,e1,aH,UV,↓reduceIte,toNat_true]at V;omega)}}⟩)}});obtain h|aV:=aP;exact Uf h;obtain h|aS:=ao;exact Uf h;exact Ae ⟨aV,aS⟩}
lemma Jh(c e:At)(b a:ℕ):(A6 c e b a).twQs<=1/\((A6 c e b a).twQs≠0->(a=2\/a=4)/\(A6 c e b a).l1=K)/\((A6 c e b a).l1=Q->(A6 c e b a).twQs=0):=by{dsimp only[A6];split_ifs<;>simp_all}
lemma DQ(e:At)(c a b:ℕ):(B3 e c a b).twQs<=1/\((B3 e c a b).twQs≠0->b=2\/b=4):=by{dsimp only[B3];split_ifs<;>simp_all [B4]}
lemma BO(f:At)(a:L)(b c:ℕ)(e:At):(BI f a b c e).twQs<=1/\((BI f a b c e).twQs≠0->c=2\/c=4):=by{dsimp only[BI];have h:=DQ e 0 b c;split_ifs<;>simp_all [B4]}
lemma DR(f:At)(a:L)(b c:ℕ)(e:At):(BF f a b c e).twQs<=1/\((BF f a b c e).twQs≠0->c=2\/c=4):=by{dsimp only[BF];have h:=DQ e 0 b c;have g:=DQ e 1 b c;split_ifs<;>simp_all [B4]}
lemma Gh(s m:At)(v a:ℕ)(o:L)(t twQs:ℕ)(i:L):((AR s m v a o t twQs i).twQs=0\/(AR s m v a o t twQs i).twQs=twQs)/\(AR s m v a o t twQs i).tw10<=1/\((AR s m v a o t twQs i).tw10≠0->a=2\/a=4):=by{let f (r:VM):Prop:=(r.twQs=0\/r.twQs=twQs)/\r.tw10<=1/\(r.tw10≠0->a=2\/a=4);change f _;dsimp only[AR];have e:f AQ:=by{simp[f,AQ]};(have k:∀l g n j,g<=1->(g≠0->a=2\/a=4)->f (if j==!o then⟨l,K,twQs,g,n,Q⟩else if !o then if F m 0 1 then⟨l+1,K,twQs,g,n,Q⟩else if F m 0 3 then⟨l+1,Q,twQs,g,Q,Q⟩else AQ else if F m 1 0 then⟨l+1,K,twQs,g,n,Q⟩else if F m 1 2 then⟨l+1,Q,twQs,g,Q,Q⟩else AQ):=λl g n j z A=>by{dsimp only[f];split_ifs<;>first|exact e|exact⟨Ae rfl,z,A⟩});have b:∀(c:L)(x y:VM),(c=Q->f x)->f y->f (if c=Q then x else y):=λc x y z A=>by{by_cases w:c=Q;rw[Vu w];exact z w;rw[Vv w];exact A};have q:∀l n j,f _:=λl n j=>k l 0 n j (by omega) (by omega);exact b _ _ _ (λ_=>q ..) <| b _ _ _ (λ_=>q ..) <| b _ _ _ (λ_=>q ..) <| b _ _ _ (λ_=>b _ _ _ (λ_=>e) (q ..)) <| b _ _ _ (λh=>k _ 1 _ _ (by omega) (λ_=>Uf (Vp.mp h))) <| b _ _ _ (λ_=>q ..) <| b _ _ _ (λh=>b _ _ _ (λ_=>e) (k _ 1 _ _ (by omega) (λ_=>Ae (Vp.mp h)))) e}
lemma FS(l:At)(a0:L)(q:ℕ)(g:At)(a1:L)(c1 f b:ℕ)(A o S:L):let p:=AI l a0 q g a1 c1 f b A o S;p.twQs<=1/\p.tw10<=1/\(p.twQs≠0->f=2\/f=4)/\(p.tw10≠0->A=Q\/b=2\/b=4\/b=8\/b=10)/\(p.ok=Q->p.twQs=0\/p.tw10=0):=by{intro p;dsimp only[p];let i (r:VM):Prop := r.twQs<=1/\r.tw10<=1/\(r.twQs≠0->f=2\/f=4) /\ (r.tw10≠0->A=Q\/b=2\/b=4\/b=8\/b=10)/\(r.ok=Q->r.twQs=0\/r.tw10=0);change i _;have hq:=Jh l g q f;have e:∀r:VM,r.twQs=0->r.tw10=0->i r:=λr R X=>⟨by omega,by omega,by omega,by omega,λ_=>Uf R⟩;have m:∀r:VM,r.twQs=(A6 l g q f).twQs->r.tw10=0->i r:=λr R X => ⟨R▸hq.1,by omega,λhn=>(hq.2.1 (R▸hn)).1,by omega,λ_=>Ae X⟩;have a:∀(c:L)(n P:VM),n.twQs=0->n.tw10=0->i P->i (if c=Q then n else P):=λc n P R X V=>by{by_cases Y:c=Q;rw[Vu Y];exact e n R X;rw[Vv Y];exact V};have j:∀(c:L)(n P:VM),n.twQs=(A6 l g q f).twQs->n.tw10=0->i P->i (if c=Q then n else P):=λc n P R X V=>by{by_cases Y:c=Q;rw[Vu Y];exact m n R X;rw[Vv Y];exact V};have x:∀(c:L)(n P:VM),(c=Q->i n)->i P->i (if c=Q then n else P):=λc n P R X=>by{by_cases Y:c=Q;rw[Vu Y];exact R Y;rw[Vv Y];exact X};(have aj:∀d sh v,i ⟨d,sh,0,if(b==8||b==10)=Q then 1 else 0,v,Q⟩:=λd sh v=>by{(refine⟨Vk 1,by dsimp only;split_ifs<;>omega,λh=>Vx rfl h,λhn=>?_,λ_=>Uf rfl⟩);dsimp only at hn;split_ifs at hn with h;simp only[or_eq_true,Vp]at h;grind;omega});have ag:∀d sh v,A=Q->i ⟨d,sh,0,1,v,Q⟩:=λ_ _ _ h=>⟨Vk 1,Nat.le_refl 1,λh0=>Vx rfl h0,λ_=>Uf h,λ_=>Uf rfl⟩;have k:∀(c:L)(n P:VM) d sh v,n.twQs=0->n.tw10=0->i P -> i (if b>=7 then(if c=Q then n else⟨d,sh,0,if(b==8||b==10)=Q then 1 else 0,v,Q⟩)else P):=λ_ _ _ _ _ _ R X V=>by{by_cases h7:b>=7;rw[Vu h7];exact a _ _ _ R X (aj ..);rw[Vv h7];exact V};(have G:∀l1 d0 v1,(A6 l g q f).twQs=0->i (AR l g c1 b l1 d0 (A6 l g q f).twQs v1):=λl1 d0 v1 af=>by{obtain⟨hA,hB,hC⟩:=Gh l g c1 b l1 d0 (A6 l g q f).twQs v1;have hq0':=hA.elim id (λh=>h.trans af);exact⟨by omega,hB,by omega,λhn=>by obtain rfl | rfl:=hC hn<;>grind,λ_=>Uf hq0'⟩});(cases a0<;>cases a1);exact e _ rfl rfl;({(dsimp only[AI];repeat apply a _ _ _ rfl rfl);exact e _ rfl rfl});({(dsimp only[AI,Cp];repeat apply a _ _ _ rfl rfl);by_cases h9:(!(A6 l g q f).l1)=Q;{rw[Vu h9];exact m _ rfl rfl};rw[Vv h9];have af:(A6 l g q f).twQs=0:=hq.2.2 (by cases h':(A6 l g q f).l1;rw[h']at h9;exact Vx rfl h9;rfl);dsimp only[Bo];generalize (if(((!(A6 l g q f).l1&&o||(A6 l g q f).l1&&!F g 3 2&&!F g 3 0)&&F l 2 1)=Q)then K else F l 2 3)=sh1;cases sh1;({(simp only[UX,↓reduceIte];repeat apply j _ _ _ rfl rfl);exact x _ _ _ (ag _ _ _) (k _ _ _ _ _ _ rfl rfl (e _ rfl rfl))});{(simp only[UW,UV,↓reduceIte];repeat (first|apply j _ _ _ rfl rfl|apply a _ _ _ rfl rfl));exact x _ _ _ (ag _ _ _) (x _ _ _ (λ_=>a _ _ _ rfl rfl (e _ rfl rfl)) (k _ _ _ _ _ _ rfl rfl (G Q _ Q af)))}});{dsimp only[AI,Cq];apply a _ _ _ rfl rfl;by_cases y:(!F g 0 1&&!F g 0 3&&!F g 2 1&&!F g 2 3)=Q;{rw[Vu y];exact e _ rfl rfl};(rw[Vv y];repeat apply a _ _ _ rfl rfl);apply x _ _ _ (λ_=>by (repeat apply a _ _ _ rfl rfl);exact e _ rfl rfl);apply x _ _ _ (λ_=>by (repeat apply a _ _ _ rfl rfl);exact e _ rfl rfl);dsimp only[BW];by_cases U:(F g 0 1&&(F l 0 2||!Al g&&f !=0))=Q;({(rw[Vu U];repeat (first|apply a _ _ _ rfl rfl|apply j _ _ _ rfl rfl));exact e _ rfl rfl});(rw[Vv U];repeat (first|apply a _ _ _ rfl rfl|apply j _ _ _ rfl rfl));dsimp only[Bz];generalize (if(((!(A6 l g q f).l1&&!F g 2 3&&!F g 2 1||(A6 l g q f).l1&&o)&&F l 2 1)=Q)then K else F l 2 3)=sh1;cases sh1;{simp only[UX,↓reduceIte];(repeat apply j _ _ _ rfl rfl);exact e _ rfl rfl};{simp only[UW,UV,↓reduceIte];by_cases ad:F g 2 3=Q;{rw[Vu ad];exact m _ rfl rfl};rw[Vv ad];by_cases ae:F g 2 1=Q;{rw[Vu ae];exact m _ rfl rfl};rw[Vv ae];apply a _ _ _ rfl rfl;refine x _ _ _ (λh=>ag _ _ _ (UU.mp h).1) (x _ _ _ (λ_=>a _ _ _ rfl rfl (e _ rfl rfl)) (k _ _ _ _ _ _ rfl rfl (G K _ Q ?_)));by_cases ac:(A6 l g q f).l1=Q;exact hq.2.2 ac;have z:(A6 l g q f).l1=K:=UT.mpr ac;by_cases w:F l 0 2=Q;{simp[A6,w]};by_cases t:F g 0 2=Q;{simp[A6,w,t]};by_cases s:F g 0 3=Q;{simp[A6,w,t,s]at z};have O:F g 0 1=Q:=by{cases h':F g 0 1;exact Vx (by simp[h',UT.mpr s,UT.mpr ae,UT.mpr ad]) y;rfl};cases aa:Al g;{cases ak:(f !=0);rw[bne_eq_false_iff_eq.mp ak];exact Do l g q;exact Vx (by simp[O,aa,ak]) U};{simp only[Al,UT.mpr t,UT.mpr s,O,U1,U0]at aa;by_cases ab:F g 1 2=Q;simp[A6,w,t,s,O,ab];simp[A6,w,t,s,O,ab]at aa z;simp[aa]at z}}}}
lemma Iv{n:ℕ}{e:Z n}{c:Fin n}{a b g:L}{f:ℕ}(h:EF (I e c) a b g=T f):(g=K->(a=b/\(f:ℤ)-1=0)\/(a≠b/\(e c (K,a) (K,b)\/e c (Q,a) (Q,b))/\(f:ℤ)-1=0)\/(a≠b/\e c (K,a) (Q,b)/\(f:ℤ)-1=-1)\/(a≠b/\e c (Q,a) (K,b)/\(f:ℤ)-1=1))/\(g=Q->(a=b/\(f:ℤ)-1=0)\/(a≠b/\(e c (K,a) (K,b)\/e c (Q,a) (Q,b))/\(f:ℤ)-1=0)\/(a≠b/\e c (K,a) (Q,b)/\(f:ℤ)-1=1)\/(a≠b/\e c (Q,a) (K,b)/\(f:ℤ)-1=-1)):=by{have i:∀u v,F (I e c) u v=Q->e c (A9 u) (A9 v):=λu v r=>AA.mp r;(cases a<;>cases b<;>cases g<;>dsimp only[EF]at h);(all_goals try (simp only[beq_self_eq_true,↓reduceIte,Vg]at h;subst h;constructor<;>intro _<;>exact Uf ⟨rfl,by norm_num⟩));all_goals {simp only[UV,↓reduceIte,Vp,Bool.true_eq_false]at h;split_ifs at h with m q o;({cases h;obtain j|l:=Bool.or_eq_true_iff.mp m;({constructor<;>intro _<;>exact Ae (Uf ⟨by decide,Uf (i _ _ j),by norm_num⟩)});{constructor<;>intro _<;>exact Ae (Uf ⟨by decide,Ae (i _ _ l),by norm_num⟩)}});({cases h;constructor<;>intro k<;>first|exact Uk k | exact Ae (Ae (Uf ⟨by decide,i _ _ q,by norm_num⟩))});{cases h;constructor<;>intro k<;>first|exact Uk k | exact Ae (Ae (Ae ⟨by decide,i _ _ o,by norm_num⟩))}}}
lemma Gi{n:ℕ}(t:Uh n)(o:VI n):J ((o.map (A2 t)).reverse.map AX)=Az t (Aq (J o)):=by{funext i u v;obtain⟨w,r⟩:=u;obtain⟨s,q⟩:=v;apply propext;constructor;{rintro⟨y,e,a,b,c⟩;rw[Vb]at e;obtain⟨x,f,rfl⟩:=e;rw[Ve,Vb]at f;obtain⟨m,l,rfl⟩:=f;simp only[AX,A2,Vn]at a b c;subst a;have g:xor t.1 s=m.s1:=by{rw[<-c.1,Cf]};have h:xor (t.2 m.tid) q=m.l1:=by{rw[<-c.2,Cf]};have j:xor t.1 w=m.s2:=by{rw[<-b.1,Cf]};have k:xor (t.2 m.tid) r=m.l2:=by{rw[<-b.2,Cf]};exact⟨m,l,rfl,Vm g.symm h.symm,Vm j.symm k.symm⟩};{rintro⟨m,l,a,b,c⟩;subst a;simp only[Vn]at b c;refine⟨AX (A2 t m),Vb.mpr ⟨A2 t m,Ve.mpr (Vb.mpr ⟨m,l,rfl⟩),rfl⟩,rfl,Vm ?_ ?_,Vm ?_ ?_⟩;{dsimp only[AX,A2];rw[c.1,Cf]};{dsimp only[AX,A2];rw[c.2,Cf]};{dsimp only[AX,A2];rw[b.1,Cf]};{dsimp only[AX,A2];rw[b.2,Cf]}}}
lemma Ji{n:ℕ}{g:Z n}{i:Fin n}{s t:Uh n}{k:VI n}(v:H g s k t)(h:s.2 i=Q)(l:∀s1 s2,¬g i (s1,Q) (s2,K)):∀m∈k,m.tid=i->m.l1=Q:=by{induction k generalizing s with| nil=>{intro m r;cases r} | cons o y x=>{obtain⟨_,a,j,c⟩:=v;have b:(Ag s o).2 i=Q:=by{by_cases w:o.tid=i;{subst w;rw[a]at h;rw[h]at j;cases e:o.l2;{rw[e]at j;exact Vx j (l _ _)};{simp[Ag,e]}};{simp[Ag,Function.update_of_ne (Vo w),h]}};intro m r f;obtain rfl|q:=U7.mp r;{rw[f]at a;exact a.symm.trans h};{exact x c b m q f}}}
lemma GK{n:ℕ}{tr:VI n}{t:Uh n}(bc:H (J tr) (K,D) tr t){i0 i1:Fin n}(_hne:i0≠i1){a0 a1:L}(p0:VJ n (J tr) K)(aV:p0.tid=i0)(ai:p0.kind.activeBit=T a0)(p1:VJ n (J tr) Q)(aw:p1.tid=i1)(ac:p1.kind.activeBit=T a1):let o:=J tr;let Ur:=Az t (Aq o);let as:=if t.1 then i0 else i1;let S:=if t.1 then i1 else i0;let aM:=if t.1 then xor a0 (t.2 i0)else xor a1 (t.2 i1);let ab:=if t.1 then xor a1 (t.2 i1)else xor a0 (t.2 i0);∃tr_pre tr_suf:VI n,tr=tr_pre++tr_suf/\(Al (I o i0)=Q\/Al (I o i1)=Q\/∃v Y,(∀m∈v,m∈tr_pre)/\H (J tr_pre) (K,D) v Y/\Y.1=Q)/\D2 o tr_pre i0 i1 a0 a1/\(let g:=(tr_suf.map (A2 t)).reverse.map AX;(Al (I Ur as)=Q\/Al (I Ur S)=Q\/∃v Y,(∀m∈v,m∈g)/\H (J g) (K,D) v Y/\Y.1=Q)/\D2 Ur g as S aM ab):=by{intro o Ur as S aM ab;(have ad:∀{m:VH n},m∈tr->∃e q s,tr=e++m::q/\H o (K,D) e s/\H o s (m::q) t/\s.1=m.s1/\s.2 m.tid=m.l1/\(Ag s m).1=m.s2/\(Ag s m).2 m.tid=m.l2/\let g:=((m::q).map (A2 t)).reverse.map AX;let z:=(q.map (A2 t)).reverse.map AX;H (J g) (K,D) g (A1 t s)/\(∀x∈z,x∈g)/\H (J g) (K,D) z (A1 t (Ag s m)):=λ{m} hm=>by{obtain⟨e,q,c⟩:=Va hm;obtain⟨s,k,O⟩:=Ax.mp (c▸bc);(have a2:A1 t t=(K,D):=by{ext j<;>simp[A1]});have am:=Bk (C0 t O);rw[a2]at am;have f:∀x∈(q.map (A2 t)).reverse.map AX,x∈((m::q).map (A2 t)).reverse.map AX:=λx hx=>by{simp only[List.map_cons,List.reverse_cons,List.map_append,U8];exact Uf hx};have aJ:=Bk (C0 t O.2.2.2);rw[a2]at aJ;rw[<-c]at k O;exact⟨e,q,s,c,k,O,O.1,O.2.1,rfl,by simp[Ag],Ap am,f,AT (Au f) (Ap aJ)⟩});have y:∀{j u1 u2 v1 v2},o j (u1,u2) (v1,v2)->∃e q s m,tr=e++m::q/\H o (K,D) e s/\H o s (m::q) t/\s.1=u1/\s.2 j=u2/\(Ag s m).1=v1/\(Ag s m).2 j=v2/\let g:=((m::q).map (A2 t)).reverse.map AX;let z:=(q.map (A2 t)).reverse.map AX;(∀x∈z,x∈g)/\H (J g) (K,D) z (A1 t (Ag s m)):=λ⟨m,hm,aD,hu,hv⟩=>by{obtain⟨e,q,s,c,k,O,h1,h2,h3,h4,_,f,l⟩:=ad hm;rw[(Vz hu).1]at h1;rw[aD,(Vz hu).2]at h2;rw[(Vz hv).1]at h3;rw[aD,(Vz hv).2]at h4;exact⟨e,q,s,m,c,k,O,h1,h2,h3,h4,f,l⟩};have ae:∀{e s m},H o (K,D) e s->m∈e->∃p1' Y,(∀x∈p1',x∈e)/\H (J e) (K,D) p1' Y/\Y.1=m.s1/\Y.2 m.tid=m.l1:=λhp hm=>by{obtain⟨p1',p2',rfl⟩:=Va hm;obtain⟨Y,hp1',hp2'⟩:=Ax.mp (Ap hp);exact⟨p1',Y,λx hx=>VA _ hx,AT (Au λx hx=>VA _ hx) (Ap hp1'),hp2'.1,hp2'.2.1⟩};have X:∀(U':Z n)(aK:VI n)(i0' i1':Fin n)(a0' a1':L),U' i1' (Q,!a1') (K,a1')->D2 U' aK i0' i1' a0' a1':=λU' aK i0' i1' a0' a1' h=>by{cases ha:a1';exact Ae (Ae (Uf ⟨rfl,by simpa[ha]using h⟩));exact Ae (Ae (Ae (Uf ⟨rfl,by simpa[ha]using h⟩)))};(have A:∀(b a:L),xor b (xor a b)=a/\xor b (!(xor a b))=!a:=λb a=>by{cases b<;>cases a<;>exact⟨rfl,rfl⟩});have R:∀e s,H o (K,D) e s->s.1=Q -> Al (I o i0)=Q\/Al (I o i1)=Q \/ ∃v Y,(∀m∈v,m∈e)/\H (J e) (K,D) v Y/\Y.1=Q := λe s hp h1=>Ae (Ae ⟨e,s,λ_ hx=>hx,Ap hp,h1⟩);have aa:∀e s,H o (K,D) e s->s.1=Q->s.2 i1=a1->D2 o e i0 i1 a0 a1 := λe s hp h1 h2=>Uf ⟨e,s,λ_ hx=>hx,Ap hp,h1,h2⟩;have r:∀(g v:VI n)(Y:Uh n),(∀x∈v,x∈g)->H (J g) (K,D) v (A1 t Y) -> xor t.1 Y.1=Q->(Al (I Ur as)=Q\/Al (I Ur S)=Q \/ ∃tr_b sb,(∀m∈tr_b,m∈g)/\H (J g) (K,D) tr_b sb/\sb.1=Q) /\ (xor (t.2 S) (Y.2 S)=ab->D2 Ur g as S aM ab):=λ_ v Y aF hv h1=>⟨Ae (Ae ⟨v,A1 t Y,aF,hv,h1⟩),λh2=>Uf ⟨v,A1 t Y,aF,hv,h1,h2⟩⟩;cases V:t.1;({obtain⟨t0,k0,G⟩:=p0;dsimp only at aV ai G;subst t0;cases k0 with| alt1=>{cases ai} | pres2B a0'=>{cases ai;obtain⟨m,hm,aD,a5,aR⟩:=CL (aw▸DC p1 ac);obtain⟨e,q,s,c,k,_,w,av,_,_,aC,_,_⟩:=ad hm;rw[a5]at w;rw[aD,aR]at av;exact⟨e,m::q,c,R e s k w,aa e s k w av,(r _ _ s (λ_ hx=>hx) aC (by simp[V,w])).1,X _ _ _ _ _ _ (by simp only[Ur,Az,Aq,V,S,ab,UV,↓reduceIte,Bool.false_xor,(A (t.2 i0) a0).1,(A (t.2 i0) a0).2];exact G.1)⟩} | pres2A a0'=>{cases ai;dsimp only[AU]at G;obtain⟨e,q,s,m,c,_,_,_,_,U,al,f,l⟩:=y G.2;have a4:Al (I o i0)=Q:=by{cases P:a0;rw[P,UX]at G;simp[o,Al,F,A9,AA.mpr G.1,AA.mpr G.2];rw[P,UW,UX]at G;simp[o,Al,F,A9,AA.mpr G.2]};have h5:a0=K\/o i0 Ab Ac\/o i0 Ab Aa:=by{cases P:a0;exact Uf rfl;rw[P,UW]at G;exact Ae (Ae G.2)};have hs:=r _ _ (Ag s m) f l (by simp[V,U]);exact⟨e,m::q,c,Uf a4,Ae (Ae (Ae (Ae h5))),hs.1,hs.2 (by simp[S,ab,V,al,Vy])⟩} | pres1 a0'=>{cases ai;dsimp only[Ai]at G;obtain⟨e,q,s,m,c,k,O,w,ay,U,al,f,l⟩:=y G;have hs:=r _ _ (Ag s m) f l (by simp[V,U]);cases P:a0;{exact⟨e,m::q,c,Uf (by rw[P,UX]at G;simp[o,Al,F,A9,AA.mpr G]),Ae (Ae (Ae (Ae (Uf rfl)))),hs.1,hs.2 (by simp[S,ab,V,al,Vy])⟩};{have ar:Al (I o i0)=Q\/Al (I o i1)=Q\/∃v Y,(∀x∈v,x∈e)/\H (J e) (K,D) v Y/\Y.1=Q:=by{by_cases a3:Al (I o i0)=Q;exact Uf a3;right;right;obtain⟨s1,s2,⟨m0,a6,be,aZ,hv0'⟩⟩:=AV k (i:=i0) (by simp[ay,P]);have aQ:s1=Q:=by{cases s1;swap;rfl;exfalso;apply a3;rw[ay,P]at hv0';have aU:o i0 Ab (s2,Q):=Au (λx hx=>by rw[c];exact VA _ hx) _ _ _ ⟨m0,a6,be,aZ,hv0'⟩;cases s2;have a8:o i0 Ac Aa:=by{rwa[P]at G};simp[Al,F,A9,AA.mpr aU,AA.mpr a8];simp[Al,F,A9,AA.mpr aU]};obtain⟨p1',Y,aL,aN,h1,_⟩:=ae k a6;exact⟨p1',Y,aL,aN,h1.trans ((Vw Prod.fst aZ).trans aQ)⟩};refine⟨e,m::q,c,ar,Ae (Uf ⟨rfl,e,s,λ_ hx=>hx,Ap k,w,by rw[ay,P],?_⟩),hs.1,hs.2 (by simp[S,ab,V,al,Vy])⟩;intro aX bb bd ba a9;cases aB:s.2 i1;exact Uf rfl;right;(have ap:∀s1 s2,¬o i1 (s1,Q) (s2,K):=λs1 s2=>by{cases s1<;>cases s2;exact bb;exact bd;exact ba;exact a9});obtain⟨m1,aW,aI,aS,au⟩:=CL (aw▸DC p1 ac);rw[aX]at au;have ax:m1∈e:=by{rw[c,U8]at aW;obtain h|h:=aW;exact h;have:=Ji O aB ap m1 h aI;rw[au]at this;exact Uk this};obtain⟨p1',sb,aL,aN,h1,h2⟩:=ae k ax;exact⟨p1',sb,aL,aN,h1.trans aS,by rw[<-aI];exact h2.trans au⟩}}});{obtain⟨t1,k1,ao⟩:=p1;dsimp only at aw ac ao;subst t1;cases k1 with| alt1=>{cases ac} | pres1 a1'=>{cases ac;obtain⟨e,q,s,m,c,k,_,w,ag,U,ah,f,l⟩:=y ao;have hs:=r _ _ (Ag s m) f l (by simp[V,U]);exact⟨e,m::q,c,R e s k w,aa e s k w ag,hs.1,hs.2 (by simp[S,ab,V,ah,Vy])⟩} | pres2A a1'=>{cases ac;obtain⟨e,q,s,m,c,k,_,w,_,U,ah,f,l⟩:=y ao.2;have hs:=r _ _ (Ag s m) f l (by simp[V,U]);exact⟨e,m::q,c,R e s k w,X _ _ _ _ _ _ ao.2,hs.1,hs.2 (by simp[S,ab,V,ah,Vy])⟩} | pres2B a1'=>{cases ac;obtain⟨e,q,s,m,c,k,_,w,ag,U,_,f,l⟩:=y ao.1;exact⟨e,m::q,c,R e s k w,aa e s k w ag,(r _ _ (Ag s m) f l (by simp[V,U])).1,X _ _ _ _ _ _ (by simp only[Ur,Az,Aq,V,S,ab,↓reduceIte,Bool.true_xor,(A (t.2 i1) a1).1,(A (t.2 i1) a1).2];exact ao.1)⟩}}}
lemma Ep{n:ℕ}{t:Uh n}{a:VI n}{q:Fin n}(h:∃g∈(a.map (A2 t)).reverse.map AX,g.tid=q/\g.l2=Q):∃m3∈a,m3.tid=q/\m3.l1=!t.2 q:=by{obtain⟨g,c,b,f⟩:=h;rw[Vb]at c;obtain⟨k,e,rfl⟩:=c;rw[Ve,Vb]at e;obtain⟨m,i,rfl⟩:=e;simp only[AX,A2]at b f;subst b;exact⟨m,i,rfl,by cases l:t.2 m.tid<;>cases j:m.l1<;>simp_all⟩}
lemma Et{n:ℕ}{P:Z n}{t:Uh n}{V g f:VI n}(l:H P (K,D) V t)(e:V=g++f){s:Ub n}{U X:Ua n}{a b:Ug (Fin n)}(G:∀j∈s,T j≠a->U j=K)(A:∀j∈s,T j≠b->X j=t.2 j)(R:∀q,a=T q->U q=Q)(S:∀q,b=T q->X q=!t.2 q)(z:∀q,a=T q->(∃m1∈g,m1.tid=q/\m1.l2=Q)\/∃s1 s2,J V q (s1,Q) (s2,K))(O:∀q,b=T q->∃m3∈(f.map (A2 t)).reverse.map AX,m3.tid=q/\m3.l2=Q):∀j∈s,U j≠X j->∃s1 s2,J V j (s1,U j) (s2,X j):=by{intro j m k;(by_cases x:a=T j<;>by_cases y:b=T j);({(rw[R j x,S j y]at k ⊢;have c:t.2 j=Q:=by{cases Y:t.2 j<;>simp_all});rw[c];simp only[UW];obtain⟨m1,hm1',r,o⟩|w:=z j x;{obtain⟨m3,hm3',v,i⟩:=Ep (O j y);rw[c]at i;rw[e]at l ⊢;exact CC l hm1' hm3' r v o i};{exact w}});({(rw[R j x,A j m λh=>y h.symm]at k ⊢;have c:t.2 j=K:=by{cases Y:t.2 j<;>simp_all});rw[c];obtain⟨m1,hm1',r,o⟩|w:=z j x;{simpa[o,c]using Gg l (by rw[e];exact VA _ hm1') r (by rw[o,c];decide)};{exact w}});({(rw[G j m λh=>x h.symm,S j y]at k ⊢;have c:t.2 j=K:=by{cases Y:t.2 j<;>simp_all});rw[c];simp only[UX];obtain⟨m3,hm3',v,i⟩:=Ep (O j y);rw[c]at i;simpa[i]using FR l (by rw[e];exact VB _ hm3') v (by simp[i])});{rw[G j m λh=>x h.symm,A j m λh=>y h.symm]at k ⊢;simpa using AV l k}}
lemma GA{n:ℕ}{a:Z n}{q:Fin n}(h:Av a q 2) :
 a q Ab Aa:=by obtain⟨h,_⟩|⟨_,h⟩|⟨h,_⟩|⟨h,_⟩:=h<;>first|exact h|omega
lemma Du{n:ℕ}{a:Z n}{q:Fin n}(h:Av a q 4):a q Ab Ac/\¬a q Ac Ui:=by{obtain⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨_,b,_,c⟩:=h<;>first|exact⟨b,c⟩|omega}
lemma Jb{n:ℕ}{a:Z n}{q:Fin n}(h:Am a q 2):a q Ui Ac:=by{obtain⟨h,_⟩|⟨_,h⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩:=h<;>first|exact h|omega}
lemma Jc{n:ℕ}{a:Z n}{q:Fin n}(h:Am a q 4):(a q Ab Ac\/a q Ui Aa)/\¬a q Aa Ab:=by{obtain⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨_,b,_,c⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩:=h<;>first|exact⟨b,c⟩|omega}
lemma Iw{n:ℕ}{a:Z n}{q:Fin n}(h:Am a q 10):a q Ab Ac/\¬a q Ac Ui:=by{obtain⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨_,b,_,c⟩:=h<;>first|exact⟨b,c⟩|omega}
lemma DK{α : Type*}[DecidableEq α]{e:Ug α}{j:α}{c g a wQs w10:ℕ}(v:c=0\/g=0)(t:a<=1)(i:c=0->wQs=0)(k:g=0->w10=0)(l:(c=1/\e=T j)\/g=1\/(c=0/\g=0)):(if e=(if a=1 then T j else Uj)then(0:ℤ)else((wQs+w10:ℕ):ℤ)+(a:ℤ))<=((if c=a then 0 else if c≠0 then wQs else a)+w10:ℕ):=by{obtain⟨r,o⟩|h|⟨m,h⟩:=l;({have s:g=0:=by{omega};have b:=k s;subst b;by_cases w:a=1;{rw[Vu w,o,Vu rfl];exact Nat.cast_nonneg _};{have q:a=0:=by{omega};subst q;rw[r];split_ifs<;>push_cast<;>omega}});({have n:c=0:=by{omega};have f:=i n;subst f;rw[n];split_ifs<;>push_cast<;>omega});{have f:=i m;have b:=k h;subst f b;rw[m];split_ifs<;>push_cast<;>omega}}
def Lt{n:ℕ}(b:Z n)(t:Uh n)(a q:Fin n)(c:L):Prop:=(∀l1 l1',¬Ar b q l1 (!t.2 q)/\¬Ay b q l1' (t.2 q))\/(q=a/\c=K/\((t.2 a=K/\b a Ac Ui/\∀l1,¬Ar b a l1 Q)\/(b a Ab Aa/\t.2 a=Q/\∀s1 s2,¬b a (s1,Q) (s2,K))))
def Ix{n:ℕ}(c:Ug (Fin n))(f:Fin n)(a e b:ℕ):Prop:=∀sQs:ℕ,sQs<=1->(if c=(if sQs=1 then T f else Uj)then(0:ℤ)else((e+b:ℕ):ℤ)+(sQs:ℤ))<=((if a=sQs then 0 else if a≠0 then e else sQs)+b:ℕ)
lemma Gj{n:ℕ}{a:ℕ}{x q:Fin n}(h:(if a=1 then T x else Uj)=T q):a=1/\q=x:=by{split_ifs at h with b;exact⟨b,(Option.some.inj h).symm⟩}
lemma Eu{n:ℕ}{t:Uh n}{V A y:VI n}(R:H (J V) (K,D) V t)(G:V=A++y){W2:Ub n}{U ak ab ao:Ua n}{z b q1s q3s:Ug (Fin n)}{s a:Fin n}{w1:ℕ}{O:L}(ac:VK (J V) W2 U ak)(S:VK (J V) W2 ab ao)(X:∀j∈W2,T j≠z->U j=K)(r:∀q,b=T q->ak q=!t.2 q)(i:∀j∈W2,T j≠q1s->ab j=K)(c:∀j∈W2,T j≠q3s->ao j=t.2 j)(ai:∀q,b=T q->∃m3∈(y.map (A2 t)).reverse.map AX,m3.tid=q/\m3.l2=Q)(g:w1≠0->Av (J V) s w1)(P:w1=2\/w1=4->∃m1∈A,m1.tid=s/\m1.l2=Q)(f:∀q,q1s=T q->q=s/\(w1=2\/w1=4))(e:O=K->b=T a->t.2 a=Q->(∀s1 s2,¬J V a (s1,Q) (s2,K))->z≠T a)(x:O=decide (J V a Ab Aa/\(t.2 a=Q->∃s1 s2,J V a (s1,Q) (s2,K)))){q:Fin n}(o:b≠q3s)(m:b=T q)(ag:Lt (J V) t a q O):q∉ac.A0/\q∉S.B0∪S.AB:=by{obtain h|⟨rfl,ad,⟨ah,aw,av⟩|⟨aq,aa,v⟩⟩:=ag;{exact⟨λhA=>by have Y:=(ac.of_A0 hA).2;rw[r q m]at Y;exact(h (U q) (ab q)).1 Y.2,λhB=>by obtain⟨k,_,Y⟩:=S.of_Bm hB;rw[c q k (λh=>o (m.trans h))]at Y;exact(h (U q) (ab q)).2 Y⟩};{refine⟨λhA=>by have Y:=(ac.of_A0 hA).2;rw[r q m,ah]at Y;exact av (U q) Y.2,λhB=>?_⟩;obtain⟨k,w,_⟩:=S.of_Bm hB;have l:T q≠q1s:=λaf=>by{obtain⟨rfl,ar|aA⟩:=f q af.symm;{have ae:O=Q:=by{rw[x];exact Vr ⟨GA (ar▸g (by omega)),λht'=>by rw[ah]at ht';exact Uk ht'⟩};rw[ad]at ae;exact Uk ae};{exact(Du (aA▸g (by omega))).2 aw}};exact w ((i q k l).trans (by rw[c q k (λh=>o (m.trans h)),ah]))};{refine⟨λhA=>by{obtain⟨k,w,_⟩:=ac.of_A0 hA;exact w ((X q k λh=>e ad m aa v h.symm).trans (by rw[r q m,aa];rfl))},λhB=>?_⟩;obtain⟨k,_,Y⟩:=S.of_Bm hB;have l:T q≠q1s:=λaf=>by{obtain⟨rfl,hw⟩:=f q af.symm;obtain⟨m1,hm1',au,ax⟩:=P hw;obtain⟨m3,hm3',an,as⟩:=Ep (ai q m);obtain⟨s1',s2',hs⟩:=CC (G▸R) hm1' hm3' au an ax (by rw[as,aa];rfl);exact v s1' s2' (by rwa[<-G]at hs)};have aB:J V q Ui Ac:=by{have hb:=Y.2.1;rwa[i q k l,c q k (λh=>o (m.trans h)),aa]at hb};exact Uk (FZ R v aq aB).1}}
lemma Iy{n:ℕ}{t:Uh n}{R o g:VI n}(ah:H (J R) (K,D) R t)(X:R=o++g){im f:Fin n}{am:L}{w1 w3:ℕ}{b a:Fin n}{W2:Ub n}(an:(univ.erase im).erase f=W2)(y:w1=2\/w1=4->∃m1∈o,m1.tid=b/\m1.l2=Q)(w:w3=2\/w3=4->∃m3∈(g.map (A2 t)).reverse.map AX,m3.tid=a/\m3.l2=Q){A z:VL}(ab:A.twQs<=1/\(A.twQs≠0->w1=2\/w1=4))(Y:z.twQs<=1/\(z.twQs≠0->w3=2\/w3=4))(ag:VO (J R) im f A.d A.sh am A.ol (if A.twQs=1 then T b else Uj) K K K)(ak:VO (Az t (Aq (J R))) im f z.d z.sh (xor am (t.2 im)) z.ol (if z.twQs=1 then T a else Uj) K K K):∃(e c:Ua n)(m l:VI n)(_pts:VK (J R) W2 e c),H (J R) (K,D) m (A.sh,e)/\m.length=A.d/\e im=am/\e f=A.ol/\H (J R) (xor t.1 z.sh,c) l t/\l.length=z.d/\c im=am/\c f=xor (t.2 f) z.ol/\(∀j∈W2,T j≠(if A.twQs=1 then T b else Uj)->e j=K)/\(∀j∈W2,T j≠(if z.twQs=1 then T a else Uj)->c j=t.2 j)/\(∀q,(if A.twQs=1 then T b else Uj)=T q->e q=Q)/\(∀q,(if z.twQs=1 then T a else Uj)=T q->c q=!t.2 q):=by{obtain⟨e,m,ai,S,U,ad,x,s,_,_,_⟩:=ag.build;obtain⟨c,l,aj,ac,O,V,v,h,_⟩:=G2 ak;have k:∀j∈W2,j≠im/\j≠f:=λj hj=>by{rw[<-an]at hj;exact⟨(Um.mp (Um.mp hj).2).1,(Um.mp hj).1⟩};have r:∀j∈W2,T j≠(if A.twQs=1 then T b else Uj)->e j=K:=λj hj=>x j (k j hj).1 (k j hj).2;have i:∀j∈W2,T j≠(if z.twQs=1 then T a else Uj)->c j=t.2 j:=λj hj=>v j (k j hj).1 (k j hj).2;obtain⟨aq⟩:=F8 (P:=J R) W2 e c (Et ah X r i (λq G=>(s q G).2.2) (λq G=>(h q G).2.2) (λq G=>by obtain⟨h1,rfl⟩:=Gj G;exact Uf (y (ab.2 (by omega)))) (λq G=>by obtain⟨h3,rfl⟩:=Gj G;exact w (Y.2 (by omega))));exact⟨e,c,m,l,aq,ai,S,U,ad,aj,ac,by rw[O];cases t.2 im<;>cases am<;>rfl,V,r,i,λq G=>(s q G).2.2,λq G=>(h q G).2.2⟩}
lemma GM{n:ℕ}(hn:5<=n){P:Z n}{s0 t:Uh n}{X ah G:VI n}(aD:An P s0 t X)(aZ:s0.1=K)(a9:s0.2=D)(ax:H (J X) (K,D) X t)(ak:X=ah++G){im ao:Fin n}(aR:im≠ao){am:L}{c1 cP w1 w3:ℕ}{R a:Fin n}{aC:L}{x A:VM}{e b c f:ℕ}{r:ℤ}{W2:Ub n}{aV aE:Ua n}{k i:Ug (Fin n)}(U:VK (J X) W2 (D) t.2)(V:VK (J X) W2 aV aE)(aP:(univ.erase im).erase ao=W2)(ab:(U.A0.card:ℤ)-((U.B0∪U.AB).card:ℤ)<=r)(ac:∀j∈W2,T j≠k->aV j=K)(aw:∀j∈W2,T j≠i->aE j=t.2 j)(ay:∀q,k=T q->aV q=Q)(au:∀q,i=T q->aE q=!t.2 q)(aW:∀q,i=T q->∃m3∈(G.map (A2 t)).reverse.map AX,m3.tid=q/\m3.l2=Q)(s:w1≠0->Av (J X) R w1)(z:w1=2\/w1=4->∃m1∈ah,m1.tid=R/\m1.l2=Q)(ap:w3≠0->Av (Az t (Aq (J X))) a w3)(al:w3=2\/w3=4->∃m3∈(G.map (A2 t)).reverse.map AX,m3.tid=a/\m3.l2=Q)(az:e+b=0->∀q,k=T q->∀l2 l2',¬Ar (J X) q Q l2/\¬Ay (J X) q K l2')(aA:c+f=0->∀q,i=T q->Lt (J X) t a q aC)(o:aC=K->i=T a->t.2 a=Q->(∀y s2,¬J X a (y,Q) (s2,K))->k≠T a)(af:aC=decide (J X a Ab Aa/\(t.2 a=Q->∃y s2,J X a (y,Q) (s2,K))))(aJ:Ix k R x.twQs e b)(aG:Ix i a A.twQs c f)(pm:VJ n (J X) Q)(be:pm.tid=im)(a2:pm.kind.activeBit=T am)(aT:pm.kind.isAlt=K)(a3:pm.kind.cost=cP)(av:1<=cP)(y s3:VL)(bd:C3 c1 cP t.1 (t.2 ao) (I (J X) ao) w1 w3 x A e b c f r y s3)(Y:y.twQs<=1/\(y.twQs≠0->w1=2\/w1=4))(ag:s3.twQs<=1/\(s3.twQs≠0->w3=2\/w3=4))(aQ:VO (J X) im ao y.d y.sh am y.ol (if y.twQs=1 then T R else Uj) K K K)(aX:VO (Az t (Aq (J X))) im ao s3.d s3.sh (xor am (t.2 im)) s3.ol (if s3.twQs=1 then T a else Uj) K K K):X.length<=3*n\/∃M10:ℤ,(V.A0.card:ℤ)-((V.B0∪V.AB).card:ℤ)<=M10/\(c1:ℤ)*(M10+x.sh.toNat-(xor t.1 A.sh).toNat)+x.d+A.d<=12:=by{classical obtain⟨_,_,bn,a8,_,an,v⟩:=bd;obtain⟨br,a7,bt,bu,l,aU,aL,aM,aI,aS,aF,hlvs_m',aN,m,O,aa,S⟩:=Iy ax ak aP z al Y ag aQ aX;let ai:ℕ := if y.twQs=0 then 0 else if w1==4 then 0 else 1;let aj:ℕ := if s3.twQs=0 then 0 else if t.1&&w3==4 then 0 else 1;(have aq:(l.A0.card:ℤ)-((l.B0∪l.AB).card:ℤ)<=(U.A0.card:ℤ)-((U.B0∪U.AB).card:ℤ)+(ai:ℤ)+(aj:ℤ):=Eo U l m O aa S (λhz q g=>by{obtain⟨h1,rfl⟩:=Gj g;(have bc:w1=4:=Vp.mp (by dsimp only[ai]at hz;split_ifs at hz with h0 hc<;>first|exact hc|omega));have h4:=Du (bc▸s (by omega));have as:=Dl h4.1 h4.2 (a7 q) (t.2 q);exact⟨λhA=>by have hq:=(l.of_A0 hA).2;rw[aa q g]at hq;exact as.1 hq.2,λhB=>as.2 (U.of_Bm hB).2.2⟩}) (λhz q g=>by{obtain⟨h3,rfl⟩:=Gj g;(have hc:=UU.mp (by dsimp only[aj]at hz;split_ifs at hz with h0 h<;>first|exact h|omega:(t.1&&w3==4)=Q));have h4:=Du (Vp.mp hc.2▸ap (by have:=Vp.mp hc.2;omega));have as:=(CG h4.1 h4.2 (br q) K).2 hc.1;exact⟨λhA=>by have hq:=(l.of_A0 hA).2;rw[S q g]at hq;exact as.1 hq.2,λhB=>as.2 (U.of_Bm hB).2.2⟩}));have w:=(Iv a8).2 rfl;rw[<-aI,<-aN]at w;rcases Ik hn aD aZ a9 aR be a2 aT a3 av aU aL aM aS aF hlvs_m' aP l w (le_trans aq (show _<=r+(ai:ℤ)+(aj:ℤ)by clear*- ab;linarith)) (by simpa[ai,aj]using an)with bg|aH;exact Uf bg;right;have a5:=C5 (wp1:=e+b) (ws1:=y.twQs) (wp3:=c+f) (ws3:=s3.twQs) V.sub_A0 l.sub_Bm (λ_ h=>(V.of_Bm h).1) (λ_ h=>(l.of_A0 h).1) ac aw ay au m O aa S (λj hj h1 h3=>by rw[V.iff_Bm hj,l.iff_Bm hj,h1,h3]) (λj hj h1 h3=>by rw[V.iff_A0 hj,l.iff_A0 hj,h1,h3]) (λae hz q g=>have h:=az hz q g (aE q) (a7 q); ⟨λhA=>by have hq:=(V.of_A0 hA).2;rw[ay q g]at hq;exact h.1 hq.2,λhB=>by obtain⟨bm,_,hq⟩:=l.of_Bm hB;rw[m q bm (λh=>ae (g.trans h))]at hq;exact h.2 hq⟩) (λ_ hz q g=>by rw[hz]at g;cases g) (λae hz q g=>Eu ax ak V l ac au m O aW s z (λq' hq'=>by obtain⟨bv,bk⟩:=Gj hq';exact⟨bk,Y.2 (by omega)⟩) o af ae g (aA hz q g)) (λ_ hz q g=>by rw[hz]at g;cases g);have bp:=aJ y.twQs Y.1;have bs:=aG s3.twQs ag.1;(have bb:(if y.sh=Q/\xor t.1 s3.sh=K then(-1:ℤ)else 0)=(if(y.sh&&!(xor t.1 s3.sh))=Q then -1 else 0):=by{cases y.sh<;>cases xor t.1 s3.sh<;>rfl});exact⟨(if(y.sh&&!(xor t.1 s3.sh))=Q then(-1:ℤ)else 0)-((bn:ℤ)-1) + ((if x.twQs=y.twQs then 0 else if x.twQs≠0 then e else y.twQs)+b:ℕ) + ((if A.twQs=s3.twQs then 0 else if A.twQs≠0 then c else s3.twQs)+f:ℕ),by clear*- a5 aH bp bs bb;rw[<-bb];linarith,by clear*- v;push_cast at v ⊢;linarith⟩}
lemma GN{n:ℕ}(hn:5<=n){P:Z n}{s0 t:Uh n}{S aa X:VI n}(as:An P s0 t S)(aP:s0.1=K)(aV:s0.2=D)(aJ:H (J S) (K,D) S t)(aD:S=aa++X){i0 i1:Fin n}(bf:i0≠i1){a0:L}{c0 w1 w3:ℕ}(bb:c0=1\/c0=2){V w:Fin n}{r s:VM}{b c a e:ℕ}{l:ℤ}{aA au:Ua n}{i k:Ug (Fin n)}(G:VK (J S) ((univ.erase i0).erase i1) (D) t.2)(y:VK (J S) ((univ.erase i0).erase i1) aA au)(A:(G.B0.card:ℤ)-((G.A0∪G.AB).card:ℤ)<=l)(ap:∀j∈(univ.erase i0).erase i1,T j≠i->aA j=K)(an:∀j∈(univ.erase i0).erase i1,T j≠k->au j=t.2 j)(ao:∀q,i=T q->aA q=Q)(al:∀q,k=T q->au q=!t.2 q)(aj:w1=2\/w1=4->∃m1∈aa,m1.tid=V/\m1.l2=Q)(ai:w3≠0->Av (Az t (Aq (J S))) w w3)(af:w3=2\/w3=4->∃m3∈(X.map (A2 t)).reverse.map AX,m3.tid=w/\m3.l2=Q)(am:b+c=0->∀q,i=T q->∀l2 l2',¬Ay (J S) q Q l2/\¬Ar (J S) q K l2')(aq:a+e=0->∀q,k=T q->∀l1 l1',¬Ay (J S) q l1 (!t.2 q)/\¬Ar (J S) q l1' (t.2 q))(ay:Ix i V r.twQs b c)(aw:Ix k w s.twQs a e)(p0:VJ n (J S) K)(aT:p0.tid=i0)(aW:p0.kind.activeBit=T a0)(aL:p0.kind.isAlt=K)(a2:p0.kind.cost=c0)(O R:VL)(a1:Fe c0 t.1 (t.2 i1) (I (J S) i1) w3 r s b c a e l O R)(ad:O.twQs<=1/\(O.twQs≠0->w1=2\/w1=4))(Y:R.twQs<=1/\(R.twQs≠0->w3=2\/w3=4))(aF:VO (J S) i0 i1 O.d O.sh a0 O.ol (if O.twQs=1 then T V else Uj) K K K)(aN:VO (Az t (Aq (J S))) i0 i1 R.d R.sh (xor a0 (t.2 i0)) R.ol (if R.twQs=1 then T w else Uj) K K K):S.length<=3*n\/∃M01:ℤ,(y.B0.card:ℤ)-((y.A0∪y.AB).card:ℤ)<=M01/\(c0:ℤ)*(M01+(xor t.1 s.sh).toNat-r.sh.toNat)+r.d+s.d<=12:=by{classical obtain⟨_,_,ba,aU,_,ag,m⟩:=a1;obtain⟨aY,bc,bi,bk,g,aK,aB,aM,aI,aH,av,hlvs0',aE,z,v,ae,x⟩:=Iy aJ aD rfl aj af ad Y aF aN;let ab:ℕ := if R.twQs=0 then 0 else if !t.1&&w3==4 then 0 else 1;(have ah:(g.B0.card:ℤ)-((g.A0∪g.AB).card:ℤ)<=(G.B0.card:ℤ)-((G.A0∪G.AB).card:ℤ)+(O.twQs:ℤ)+(ab:ℤ):=En G g z v ae x (λhz q f=>by rw[hz]at f;cases f) (λhz q f=>by{obtain⟨h3,rfl⟩:=Gj f;(have hc:=UU.mp (by dsimp only[ab]at hz;split_ifs at hz with h0 h<;>first|exact h|omega:(!t.1&&w3==4)=Q));have h4:=Du (Vp.mp hc.2▸ai (by have:=Vp.mp hc.2;omega));have aQ:=(CG h4.1 h4.2 (aY q) K).1 (by cases h':t.1;rfl;simp[h']at hc);exact⟨λhB=>by have hq:=(g.of_B0 hB).2;rw[x q f]at hq;exact aQ.1 hq.2,λhA=>aQ.2 (G.of_Am hA).2.2⟩}));have o:=(Iv aU).1 rfl;rw[<-aI,<-aE]at o;rcases Ij hn as aP aV bf aT aW aL a2 (by clear*- bb;omega) aK aB aM aH av hlvs0' g o (le_trans ah (show _<=l+(O.twQs:ℤ)+(ab:ℤ)by clear*- A;linarith)) (by simpa[ab]using ag)with a4|ax;exact Uf a4;right;have aS:=C5 (wp1:=b+c) (ws1:=O.twQs) (wp3:=a+e) (ws3:=R.twQs) y.sub_B0 g.sub_Am (λ_ h=>(y.of_Am h).1) (λ_ h=>(g.of_B0 h).1) ap an ao al z v ae x (λj hj h1 h3=>by rw[y.iff_Am hj,g.iff_Am hj,h1,h3]) (λj hj h1 h3=>by rw[y.iff_B0 hj,g.iff_B0 hj,h1,h3]) (λU hz q f=>have h:=am hz q f (au q) (bc q); ⟨λhB=>by have hq:=(y.of_B0 hB).2;rw[ao q f]at hq;exact h.1 hq.2,λhA=>by obtain⟨aG,_,hq⟩:=g.of_Am hA;rw[z q aG (λh=>U (f.trans h))]at hq;exact h.2 hq⟩) (λ_ hz q f=>by rw[hz]at f;cases f) (λU hz q f=>have h:=aq hz q f (aA q) (aY q); ⟨λhB=>by have hq:=(y.of_B0 hB).2;rw[al q f]at hq;exact h.1 hq.2,λhA=>by obtain⟨aG,_,hq⟩:=g.of_Am hA;rw[v q aG (λh=>U (f.trans h))]at hq;exact h.2 hq⟩) (λ_ hz q f=>by rw[hz]at f;cases f);have bd:=ay O.twQs ad.1;have bh:=aw R.twQs Y.1;(have aZ:(if O.sh=K/\xor t.1 R.sh=Q then(-1:ℤ)else 0)=(if(!O.sh&&xor t.1 R.sh)=Q then -1 else 0):=by{cases O.sh<;>cases xor t.1 R.sh<;>rfl});exact⟨(if(!O.sh&&xor t.1 R.sh)=Q then(-1:ℤ)else 0)-((ba:ℤ)-1) + ((if r.twQs=O.twQs then 0 else if r.twQs≠0 then b else O.twQs)+c:ℕ) + ((if s.twQs=R.twQs then 0 else if s.twQs≠0 then a else R.twQs)+e:ℕ),by clear*- aS ax bd bh aZ;rw[<-aZ];linarith,by clear*- m;push_cast at m ⊢;linarith⟩}
lemma F1{n:ℕ}{o:Z n}{t:Uh n}{i0 i1:Fin n}(aX:i0≠i1){a0 a1:L}{c0 c1 w3 q3:ℕ}{az g:L}{s a:Fin n}{ao e:VM}(p0:VJ n o K)(O:p0.tid=i0)(aU:p0.kind.activeBit=T a0)(ay:p0.kind.cost=c0)(p1:VJ n o Q)(P:p1.tid=i1)(aP:p1.kind.activeBit=T a1)(aw:p1.kind.cost=c1)(ap:e.ok=Q)(w:e=AI (I (Az t (Aq o)) (if t.1 then i0 else i1)) (if t.1 then xor a0 (t.2 i0)else xor a1 (t.2 i1)) (if t.1 then c0 else c1) (I (Az t (Aq o)) (if t.1 then i1 else i0)) (if t.1 then xor a1 (t.2 i1)else xor a0 (t.2 i0)) (if t.1 then c1 else c0) w3 (if g then q3 else 0) az (if 7<=ao.d then Q else K) (if 7<=ao.d then !ao.freeOpp else K))(X:w3≠0->s≠(if t.1 then i0 else i1)/\s≠(if t.1 then i1 else i0)/\Av (Az t (Aq o)) s w3)(z:g=Q->a≠(if t.1 then i0 else i1)/\a≠(if t.1 then i1 else i0)/\Am (Az t (Aq o)) a q3)(aD:az=Q->q3=2/\g=Q/\Az t (Aq o) a Ab Aa):∃(r:Ua n)(aq:VI n)(c:Ug (Fin n)),H o (xor t.1 e.sh,r) aq t/\aq.length=e.d/\r i0=a0/\r i1=a1/\(∀j,j≠i0->j≠i1->T j≠c->r j=t.2 j)/\(∀q,c=T q->q≠i0/\q≠i1/\r q=!t.2 q)/\(e.freeOpp=Q->∀(S:Ub n)(lu:Ua n),(∀j∈S,j≠i0/\j≠i1/\lu j≠r j/\o j (!(xor t.1 e.sh),lu j) (!(xor t.1 e.sh),r j))->∃tr',H o (xor t.1 e.sh,Ad S lu r) tr' t/\tr'.length=e.d+S.card)/\((e.twQs=1/\c=T s)\/(e.tw10=1/\c=T a)\/(e.twQs=0/\e.tw10=0/\(c=Uj\/(c=T a/\g=Q/\q3=6)))):=by{let Ur:=Az t (Aq o);let Y:=xor a0 (t.2 i0);let U:=xor a1 (t.2 i1);let k:=if t.1 then i0 else i1;let l:=if t.1 then i1 else i0;let ae:=if t.1 then Y else U;let ac:=if t.1 then U else Y;let aE:=if t.1 then c0 else c1;let aF:=if t.1 then c1 else c0;(have aB:k≠l:=by{cases i:t.1<;>simp[k,l,i,aX,aX.symm]});obtain⟨A,ad,af,am,_⟩:=FQ t p0 aU;obtain⟨G,ag,ah,an,_⟩:=FQ t p1 aP;have ab:(if g then q3 else 0)≠0->a≠k/\a≠l/\Am Ur a (if g then q3 else 0):=by{intro ax;split_ifs at ax ⊢ with v;exact z v;exact Vx rfl ax};have as:az=Q->a≠k/\a≠l/\Ur a Ab Aa:=by{intro hh;obtain⟨_,v,hU⟩:=aD hh;exact⟨(z v).1,(z v).2.1,hU⟩};have au:∀{d:L}(d':L)(hd:d=d')(p:VJ n Ur d){ti:Fin n}{ai:L}{ci:ℕ},p.tid=ti->p.kind.activeBit=T ai->p.kind.cost=ci -> ∃q:VJ n Ur d',q.tid=ti/\q.kind.activeBit=T ai/\q.kind.cost=ci:=λ{_} _ hd p {_ _ _} y h2 h3=>hd▸⟨p,y,h2,h3⟩;have R:∃(q0:VJ n Ur K)(q1:VJ n Ur Q),q0.tid=k/\q0.kind.activeBit=T ae/\q0.kind.cost=aE/\q1.tid=l/\q1.kind.activeBit=T ac/\q1.kind.cost=aF:=by{cases i:t.1;{obtain⟨q0,h0⟩:=au K (by simp[i]) G (ag.trans P) (P▸ah) (an.trans aw);obtain⟨q1,y⟩:=au Q (by simp[i]) A (ad.trans O) (O▸af) (am.trans ay);exact⟨q0,q1,by simpa[k,ae,aE,l,ac,aF,Y,U,i]using⟨h0.1,h0.2.1,h0.2.2,y.1,y.2.1,y.2.2⟩⟩};{obtain⟨q0,h0⟩:=au K (by simp[i]) A (ad.trans O) (O▸af) (am.trans ay);obtain⟨q1,y⟩:=au Q (by simp[i]) G (ag.trans P) (P▸ah) (an.trans aw);exact⟨q0,q1,by simpa[k,ae,aE,l,ac,aF,Y,U,i]using⟨h0.1,h0.2.1,h0.2.2,y.1,y.2.1,y.2.2⟩⟩}};obtain⟨q0,q1,aN,aL,aM,aQ,aW,aS⟩:=R;have hr:=Gc (i0:=k) (i1:=l) aB q0 aN aL aM q1 aQ aW aS X ab as (w▸ap);rw[<-w]at hr;obtain⟨c,aR,a6⟩:=hr;obtain⟨r,aq,aY,aA,ak,al,aj,aC,V⟩:=G2 aR;(have m:∀b x:L,xor b (xor x b)=x:=λb x=>by{cases b<;>cases x<;>rfl});(have f:∀j,(j≠i0/\j≠i1)↔(j≠k/\j≠l):=λj=>by{cases i:t.1<;>simp[k,l,i,and_comm]});(refine⟨r,aq,c,aY,aA,by cases i:t.1;simpa[l,ac,Y,i,m]using al;simpa[k,ae,Y,i,m]using ak,by cases i:t.1;simpa[k,ae,U,i,m]using ak;simpa[l,ac,U,i,m]using al,λj h0 y=>aj j ((f j).mp ⟨h0,y⟩).1 ((f j).mp ⟨h0,y⟩).2,λq a9=>by obtain⟨y,h2,h3⟩:=aC q a9;exact⟨((f q).mpr ⟨y,h2⟩).1,((f q).mpr ⟨y,h2⟩).2,h3⟩,λhf S lu hS=>V (by cases e.sh<;>simp[hf]) S lu λj hj => ⟨((f j).mp ⟨(hS j hj).1,(hS j hj).2.1⟩).1,((f j).mp ⟨(hS j hj).1,(hS j hj).2.1⟩).2,(hS j hj).2.2.1,(hS j hj).2.2.2⟩,?_⟩);obtain h|h|⟨h0,h0',a2⟩:=a6;exact Uf h;exact Ae (Uf h);refine Ae (Ae ⟨h0,h0',?_⟩);obtain rfl|⟨rfl,h6⟩:=a2;exact Uf rfl;by_cases v:g=Q;{rw[Vu v]at h6;exact Ae ⟨rfl,v,h6⟩};{rw[Vv v]at h6;omega}}
lemma BA{n:ℕ}(hn:5<=n){P:Z n}{s0 t:Uh n}{tr:VI n}(aD:An P s0 t tr)(bT:s0.1=K)(b0:s0.2=D){m:M3C}{c0 c1:ℕ}{i0 i1:Fin n}(ag:i0≠i1){a0 a1:L}(dY:CS m c0 c1 t.1)(hv:CQ m c0 c1 a0 a1 (t.2 i0) (t.2 i1) (I (J tr) i0) (I (J tr) i1))(a4:∀j,j≠i0->j≠i1->∀d,¬Af (J tr j) d)(cg:(Bu m c0 c1 t.1 a0 a1 (t.2 i0) (t.2 i1)).noW0=Q->∀j,j≠i0->j≠i1->∀a,¬Ai (J tr j) K a)(c6:(Bu m c0 c1 t.1 a0 a1 (t.2 i0) (t.2 i1)).noW1=Q->∀j,j≠i0->j≠i1->∀a,¬Ai (J tr j) Q a)(cF:∀m c0 c1 ts a0 a1 tl0 tl1,CS m c0 c1 ts->CH m c0 c1 ts a0 a1 tl0 tl1=Q):tr.length<=3*n:=by{classical let l:=J tr;let Ur:=Az t (Aq l);let W2:=(univ.erase i0).erase i1;let e0:=I l i0;let e1:=I l i1;let b3:=Bb e0 t.1 (t.2 i0);let bZ:=Bb e1 t.1 (t.2 i1);let b2:=xor a0 (t.2 i0);let bU:=xor a1 (t.2 i1);have aj:I Ur i0=b3:=GE l t i0;have ai:I Ur i1=bZ:=GE l t i1;have aQ:H l (K,D) tr t:=by{have dt:s0=(K,D):=Vm bT b0;have:=Ap aD.1;rwa[dt]at this};have bS:∀j st,¬l j st st:=λj st ⟨mv,eI,_,h1,h2⟩=>BP aD eI (h1.trans h2.symm);have cd:∀j st,¬Ur j st st:=λj st h=>bS j _ h;(have dh:c0=1\/c0=2:=by{cases m<;>simp[CS]at dY<;>omega});(have cx:c1=1\/c1=2:=by{cases m<;>simp[CS]at dY<;>omega});have ct:∀{i:Fin n}{d a:L}{c:ℕ},(c=1\/c=2)->(c=1->C1 (I l i) d a=Q)->(c=2->HJ (I l i) d a=Q\/HK (I l i) d a=Q)->∃p:VJ n l d,p.tid=i/\p.kind.activeBit=T a/\p.kind.cost=c/\p.kind.isAlt=K:=λ{i d a c} hc h1 h2=>by{obtain rfl|rfl:=hc;exact⟨⟨i,.pres1 a,(BY i d a).mp (h1 rfl)⟩,rfl,rfl,rfl,rfl⟩;exact(h2 rfl).elim (λx=>⟨⟨i,.pres2A a,(EA i d a).mp x⟩,rfl,rfl,rfl,rfl⟩) (λx=>⟨⟨i,.pres2B a,(EB i d a).mp x⟩,rfl,rfl,rfl,rfl⟩)};obtain⟨p0,bV,b6,cv,cV⟩:=ct dh hv.2.2.2.2.2.2.2.1 (λh=>(hv.2.2.2.2.2.2.2.2.1 h).2);obtain⟨p1,bu,bx,bY,cc⟩:=ct cx hv.2.2.2.2.2.2.2.2.2.1 (λh=>(hv.2.2.2.2.2.2.2.2.2.2.1 h).2);obtain⟨aq⟩:=F8 (P:=l) W2 (D) t.2 (λj _ hne'=>by simpa using AV aQ hne');obtain ca|⟨cD,cO⟩:=Jg hn aD bT b0 ag dh cx hv a4 aq;exact ca;obtain⟨co,du,al,cE,b5,cH,bP⟩:=GK aQ ag p0 bV b6 p1 bu bx;let cY:=(du.map (A2 t)).reverse.map AX;have bC:∀i u v,J co i u v->l i u v:=Au λx hx=>by{rw[al];exact VA _ hx};have bw:∀i u v,J cY i u v->Ur i u v:=λi u v h=>by{rw[Gi]at h;exact Au (λx hx=>by rw[al];exact VB _ hx) i _ _ h};let aW:=Bu m c0 c1 t.1 a0 a1 (t.2 i0) (t.2 i1);(have bD:c0=2->aW.noW0=Q:=λh=>by{dsimp only[aW,Bu];cases m<;>simp[h]});(have bE:c1=2->aW.noW1=Q:=λh=>by{dsimp only[aW,Bu];cases m<;>simp[h]});obtain⟨bF,w1,dD,y,aJ⟩:=Fz bC cg cE;obtain⟨bL,q1,q1h,aU,ee,aR,dq,bG,dz,da,bH⟩:=E2 bC ag bD bE hv.2.1 hv.2.2.2.2.1 bS cg c6 dD b5;let aZ:=if t.1 then i0 else i1;let aX:=if t.1 then i1 else i0;let cM:=if t.1 then b2 else bU;let cG:=if t.1 then bU else b2;let cN:=if t.1 then c0 else c1;let cK:=if t.1 then c1 else c0;let aO:=if t.1 then aW.noW0 else aW.noW1;let bg:=if t.1 then aW.noW1 else aW.noW0;(have dM:aZ≠aX:=by{cases A:t.1<;>simp[aZ,aX,A,ag,ag.symm]});(have ay:∀{j},j≠aZ->j≠aX->j≠i0/\j≠i1:=λ{j} h0 h1 => ⟨by cases A:t.1<;>simp[aZ,aX,A]at h0 h1<;>assumption,by cases A:t.1<;>simp[aZ,aX,A]at h0 h1<;>assumption⟩);(have cf:∀(d:L),(if d then bg else aO)=Q->∀j,j≠aZ->j≠aX->∀a,¬Ai (Ur j) d a:=λd hn j eF eK a hp=>by{obtain⟨hj0',hj1'⟩:=ay eF eK;(cases d<;>cases A:t.1<;>simp only[aO,bg,A,UV,↓reduceIte]at hn);all_goals first|exact cg hn j hj0' hj1' (xor (t.2 j) a) (by simpa[Ur,Az,Aq,Ai,A]using hp) | exact c6 hn j hj0' hj1' (xor (t.2 j) a) (by simpa[Ur,Az,Aq,Ai,A]using hp)});(have aE:∀j a,Cb (I l j) a (t.2 j)=Q->Cb (I Ur j) K (xor a (t.2 j))=Q:=λj a h=>by{clear*- h;cases ha:a<;>cases dA:t.2 j<;>cases eh:t.1 <;> simp[Cb,F,A9,AA,Ur,Az,Aq,ha,dA,eh]at h ⊢<;>tauto});(have ek:Cb (I Ur aZ) K cM=Q:=by{cases A:t.1<;>simp only[aZ,cM,b2,bU,A,↓reduceIte,UV];exact aE i1 a1 hv.2.2.2.2.2.1;exact aE i0 a0 hv.2.2.1});(have el:Cb (I Ur aX) K cG=Q:=by{cases A:t.1<;>simp only[aX,cG,b2,bU,A,↓reduceIte,UV];exact aE i0 a0 hv.2.2.1;exact aE i1 a1 hv.2.2.2.2.2.1});(have cW:cN=2->aO=Q:=by{cases A:t.1<;>simp only[cN,aO,A,↓reduceIte,UV];exact bE;exact bD});(have de:cK=2->bg=Q:=by{cases A:t.1<;>simp only[cK,bg,A,↓reduceIte,UV];exact bD;exact bE});obtain⟨g,w3,bb,aa,a5⟩:=Fz bw (cf K) cH;obtain⟨z,q3,q3h,bI,dw,bJ,dy,ck,ds,dm,bd⟩:=E2 bw dM cW de ek el cd (cf K) (cf Q) bb bP;have ej:CR (if t.1 then aW.noW0 else aW.noW1) b3 bZ w3:=by{cases A:t.1;{simp only[UV,↓reduceIte]at bb ⊢;simpa[aZ,aX,aO,A,aj,ai]using FX bb};{simpa[aZ,aX,aO,A,aj,ai]using bb}};have d5:Da (if t.1 then aW.noW1 else aW.noW0) (if t.1 then aW.noW0 else aW.noW1) q3:=by{simpa[aO,bg]using dw};let qrev:L:=decide (l g Ab Aa/\(t.2 g=Q->∃s1 s2,l g (s1,Q) (s2,K)));have bq:BX Q K q3 q3h qrev=(q3,q3h):=by{dsimp only[BX];simp only[UW,U3,UV,↓reduceIte];split_ifs with h2;rw[Vp.mp h2];cases h3:q3h;rfl;exact Vx (ck h3).1 (by simp at h2;exact h2)};let ak:=BX Q K q3 q3h qrev;let ap:=if !t.1 then AI bZ bU c1 b3 b2 c0 w3 ak.1 ak.2 K K else AI b3 b2 c0 bZ bU c1 w3 ak.1 ak.2 K K;let aK:=t.1&&ap.twQs==1&&w3==2;let aP:=BX K aK q1 q1h qrev;let e:=AI e0 a0 c0 e1 a1 c1 w1 aP.1 aP.2 (7<=ap.d) (7<=ap.d&&!ap.freeOpp);let ao:=if 7<=e.d then(if !t.1 then AI bZ bU c1 b3 b2 c0 w3 ak.1 ak.2 Q (!e.freeOpp) else AI b3 b2 c0 bZ bU c1 w3 ak.1 ak.2 Q (!e.freeOpp))else ap;(have cJ:ap.ok=Q:=by{dsimp only[ap,ak];rw[bq];cases A:t.1<;>simpa[aZ,aX,cM,cG,cN,cK,A,aj,ai]using(bd K K).2.1});(have R:(aK=Q/\(q1=5\/q1=6)/\qrev=Q/\aP=(0,Q))\/(¬(aK=Q/\(q1=5\/q1=6)/\qrev=Q)/\aP=(q1,q1h)):=by{dsimp only[aP,BX];simp only[UX,U0];by_cases hc:aK=Q/\(q1=5\/q1=6)/\qrev=Q;({exact Uf ⟨hc.1,hc.2.1,hc.2.2,by obtain rfl|rfl:=hc.2.1<;>simp[hc.1,hc.2.2]⟩});{refine Ae ⟨hc,?_⟩;split_ifs with h1 h2 h3;{simp only[and_eq_true,or_eq_true,Vp]at h1;exact Vx ⟨h1.1,h1.2,h2⟩ hc};{cases hh:q1h;rfl;simp only[and_eq_true,or_eq_true,Vp,(bG hh).1]at h1;omega};{rw[Vp.mp h3]};{cases hh:q1h;rfl;exact Vx (bG hh).1 (by simp at h3;exact h3)}}});(have bc:e.ok=Q:=by{dsimp only[e];obtain⟨_,_,_,h⟩|⟨_,h⟩:=R<;>rw[h];exact(bH _ _).2.2;exact(bH _ _).2.1});(have av:ao=AI (I Ur aZ) cM cN (I Ur aX) cG cK w3 q3 q3h (if 7<=e.d then Q else K) (if 7<=e.d then !e.freeOpp else K):=by{dsimp only[ao,ap,ak];rw[bq];cases A:t.1<;>by_cases h7:7<=e.d<;>simp[A,h7,aZ,aX,cM,cG,cN,cK,aj,ai]});have ba:ao.ok=Q:=by{rw[av];exact(bd _ _).2.1};let dr:L:=xor t.1 ao.sh;let ah:ℕ := e.twQs;let ab:ℕ := if e.tw10=0 then 0 else if(aP.1=2/\aP.2=K)\/aP.1=4 then 0 else 1;let X:ℕ := if ao.twQs=0 then 0 else if !t.1&&w3==4 then 0 else 1;let ae:ℕ := if ao.tw10=0 then 0 else if(t.1/\((ak.1=2/\ak.2=K)\/ak.1=4))\/(!t.1/\ak.1=10)then 0 else 1;let ad:ℕ := if e.twQs=0 then 0 else if w1==4 then 0 else 1;let ac:ℕ := if e.tw10=0 then 0 else if aP.1=10 then 0 else 1;let Y:ℕ := if ao.tw10=0 then 0 else if(!t.1/\((ak.1=2/\ak.2=K)\/ak.1=4))\/(t.1/\ak.1=10)then 0 else 1;let G:ℕ := if ao.twQs=0 then 0 else if t.1&&w3==4 then 0 else 1;let O:ℕ := if G=1/\aK=Q/\(q1=5\/q1=6)/\qrev=K then 0 else G;let c3:=match m with|.m6=>Q | _=>K;let cZ:=match m with|.m7=>Q | _=>K;let bn:=if c3 then e0 else e1;let c9:=if c3 then t.2 i0 else t.2 i1;let bR:ℤ := (if c3 then 0 else if c0=1 then 1 else 0)+(Cc bn c9).toNat-(if Cd bn c9&&!F bn 0 3 then 1 else 0);let bj:=if cZ then e1 else e0;let dc:=if cZ then t.2 i1 else t.2 i0;let bX:ℤ := (if cZ then(0:ℤ)else if c1=1 then 1 else(t.1.toNat:ℤ))+(Cd bj dc).toNat-(if Cc bj dc&&!F bj 2 1 then 1 else 0);obtain⟨eG,dT,eq,eg⟩:=J5 (q1h:=q1h) (q3h:=q3h) (qrev:=qrev) dh cx hv dD ej ee d5 (cF m c0 c1 t.1 a0 a1 (t.2 i0) (t.2 i1) dY) cJ bc ba;let aw:L:=decide (aK=Q/\(q1=5\/q1=6)/\qrev=Q);let f:Fin n:=if aw then g else bL;let r:ℕ := if aw then 0 else if aU then q1 else 0;have ax:AI e0 a0 c0 e1 a1 c1 w1 r aP.2 (7<=ap.d) (7<=ap.d&&!ap.freeOpp)=e:=by{dsimp only[e,r,aw];obtain⟨h1,h2,h3,U⟩|⟨cU,U⟩:=R;{simp[h1,h2,h3,U]};{simp only[cU,decide_false,UV,↓reduceIte,U];exact(bH _ _).1}};have au:w3≠0->g≠i0/\g≠i1/\Av Ur g w3:=λhw=>by{obtain⟨h1,h2,h3⟩:=aa hw;obtain⟨ha,hb⟩:=ay h1 h2;exact⟨ha,hb,h3⟩};have cS:∃w:Ug (Fin n),VO l i0 i1 e.d e.sh a0 a1 w K (if e.sh then e.freeOpp else Q) (if e.sh then Q else e.freeOpp)/\((e.twQs=1/\w=T bF)\/(e.tw10=1/\w=T f)\/(e.twQs=0/\e.tw10=0/\(w=Uj\/(w=T bL/\aU=Q/\q1=6)))):=by{have dg:r≠0->f≠i0/\f≠i1/\Am l f r:=by{intro cs;dsimp only[r,f]at cs ⊢;split_ifs at cs ⊢ with c2 V;exact Vx rfl cs;exact aR V;exact Vx rfl cs};have dj:aP.2=Q->f≠i0/\f≠i1/\l f Ab Aa:=λcj=>by{obtain⟨hc1',hc2',hc3',_⟩|⟨cU,U⟩:=R;{dsimp only[f];rw[Vu (Vr ⟨hc1',hc2',hc3'⟩)];have bo:w3=2:=Vp.mp (UU.mp hc1').2;obtain⟨h0,h1,_⟩:=au (by omega);exact⟨h0,h1,(Vq hc3').1⟩};{dsimp only[f];rw[Vv (by simp[aw,cU])];rw[U]at cj;obtain⟨_,V,d6⟩:=bG cj;exact⟨(aR V).1,(aR V).2.1,d6⟩}};have df:=Gc ag p0 bV b6 cv p1 bu bx bY y dg dj (ax.symm▸bc);rw[ax]at df;obtain⟨w,c8,eC⟩:=df;refine⟨w,c8,?_⟩;obtain h|h|⟨h0,h0',as⟩:=eC;exact Uf h;exact Ae (Uf h);refine Ae (Ae ⟨h0,h0',?_⟩);obtain rfl|⟨rfl,h6⟩:=as;exact Uf rfl;right;dsimp only[r,f]at h6 ⊢;by_cases c2:aw=Q;rw[Vu c2]at h6;omega;rw[Vv c2]at h6 ⊢;by_cases V:aU=Q;rw[Vu V]at h6;exact⟨rfl,V,h6⟩;rw[Vv V]at h6;omega};obtain⟨w,c8,aB⟩:=cS;obtain⟨bW,eO,d4,dX,er,ea,dd,dN,_,dp,dn⟩:=c8.build;obtain⟨bs,eP,aG,d9,dK,en,eb,cT,dS,cz,aI⟩:=F1 ag p0 bV b6 cv p1 bu bx bY ba (av.trans (bd _ _).1.symm) aa bJ ck;have aC:=FS e0 a0 c0 e1 a1 c1 w1 r aP.2 (7<=ap.d) (7<=ap.d&&!ap.freeOpp);rw[ax]at aC;have aH:=FS (I Ur aZ) cM cN (I Ur aX) cG cK w3 (if bI then q3 else 0) q3h (if 7<=e.d then Q else K) (if 7<=e.d then !e.freeOpp else K);rw[<-av.trans (bd _ _).1.symm]at aH;(have aM:e.tw10=1->aw=K->aU=Q:=λS aT=>by{cases V:aU;swap;rfl;exfalso;have eL:r=0:=by{simp[r,aT,V]};have dx:aP.2=K:=R.elim (λ⟨h1,h2,h3,_⟩=>by have ht:aw=Q:=Vr ⟨h1,h2,h3⟩;rw[aT]at ht;exact Uk ht) λ⟨_,he⟩=>by{rw[he];exact(dq V).2};rcases aC.2.2.2.1 (by omega)with h|h|h|h|h;exact Uk (dx.symm.trans h);all_goals omega});(have bp:ao.tw10=1->bI=Q:=λS=>by{cases V:bI;swap;rfl;exfalso;rcases aH.2.2.2.1 (by omega)with h|h|h|h|h;exact Uk ((dy V).2.symm.trans h);all_goals simp[V]at h});(have cX:∀q,w=T q->(∃m1∈co,m1.tid=q/\m1.l2=Q)\/∃s1 s2,J tr q (s1,Q) (s2,K):=λq o=>by{obtain⟨S,k⟩|⟨S,k⟩|⟨_,_,as⟩:=aB;{rw[o]at k;cases k;exact Uf (aJ (aC.2.2.1 (by omega)))};({rw[o]at k;cases k;by_cases aT:aw=Q;{right;dsimp only[f];rw[Vu aT];obtain⟨dE,_,c2⟩:=Vq aT;cases dA:t.2 g;{have cl:t.1=Q:=(UU.mp (UU.mp dE).1).1;have bo:w3=2:=Vp.mp (UU.mp dE).2;exact⟨K,Q,by have h2:=GA (bo▸(aa (by omega)).2.2);simpa[Ur,l,Az,Aq,cl,dA]using h2⟩};{exact(Vq c2).2 dA}};{left;dsimp only[f];rw[Vv aT];have aY:=aM S (UT.mpr aT);refine da aY ?_;rcases aC.2.2.2.1 (by omega)with h|h|h|h|h;{rw[(R.resolve_left λ⟨h1,h2,h3,_⟩=>aT (Vr ⟨h1,h2,h3⟩)).2]at h;exact Uf (bG h).1};all_goals (simp[r,aT,aY]at h;omega)}});{obtain rfl|⟨k,V,h6⟩:=as;cases o;rw[o]at k;cases k;exact Uf (da V (Ae (Ae (Uf h6))))}});(have bK:∀q,aG=T q->∃m3∈cY,m3.tid=q/\m3.l2=Q:=λq o=>by{obtain⟨S,k⟩|⟨S,k⟩|⟨_,_,as⟩:=aI;{rw[o]at k;cases k;exact a5 (aH.2.2.1 (by omega))};({rw[o]at k;cases k;have V:=bp S;refine dm V ?_;rcases aH.2.2.2.1 (by omega)with h|h|h|h|h;exact Uf (ck h).1;all_goals (simp[V]at h;omega)});{obtain rfl|⟨k,V,h6⟩:=as;cases o;rw[o]at k;cases k;exact dm V (Ae (Ae (Uf h6)))}});have an:∀j∈W2,j≠i0/\j≠i1:=λj hj=>⟨(Um.mp (Um.mp hj).2).1,(Um.mp hj).1⟩;have a6:∀j∈W2,T j≠w->bW j=K:=λj hj=>dd j (an j hj).1 (an j hj).2;have bi:∀j∈W2,T j≠aG->bs j=t.2 j:=λj hj=>cT j (an j hj).1 (an j hj).2;have hlu_q':∀q,w=T q->bW q=Q:=λq hq=>(dN q hq).2.2;have hlv_q':∀q,aG=T q->bs q=!t.2 q:=λq hq=>(dS q hq).2.2;obtain⟨pt'⟩:=F8 (P:=l) W2 bW bs (Et aQ al a6 bi hlu_q' hlv_q' cX bK);(have be:∀{P:Prop}[Decidable P]{a:ℕ},(if a=0 then 0 else if P then 0 else 1)=0->a=1->P:=λh ha=>by{split_ifs at h<;>first|assumption | omega});have bQ:aP.1≠0->aw=K/\aP=(q1,q1h):=λh=>R.elim (λ⟨_,_,_,he⟩=>Vx (by rw[he]) h) λ⟨cU,he⟩=>⟨decide_eq_false cU,he⟩;have cu:w3=4->∀l1 l1',(t.1=K->¬Ay l g l1 (!t.2 g)/\¬Ar l g l1' (t.2 g))/\(t.1=Q->¬Ar l g l1 (!t.2 g)/\¬Ay l g l1' (t.2 g)):=λhw l1 l1'=>by{have h4:=Du (hw▸(aa (by clear*- hw;omega)).2.2);exact CG h4.1 h4.2 l1 l1'};have bm:∀{b:L},ao.tw10=1->((t.1=b/\((ak.1=2/\ak.2=K)\/ak.1=4))\/(t.1=!b/\ak.1=10))->∀l1 l1',(b=Q->¬Ay l z l1 (!t.2 z)/\¬Ar l z l1' (t.2 z))/\(b=K->¬Ar l z l1 (!t.2 z)/\¬Ay l z l1' (t.2 z)):=λ{b} S hc l1 l1'=>by{have cq:=bp S;obtain⟨d7,eo,bt⟩:=bJ cq;obtain⟨dV,hq1'⟩:=ay d7 eo;simp only[ak,bq]at hc;obtain⟨A,⟨rfl,hh⟩|rfl⟩|⟨A,rfl⟩:=hc;{have hz:=HB (Jb bt) (ds cq rfl hh) (a4 z dV hq1') l1 l1';exact⟨λhb=>hz.1 (A.trans hb),λhb=>hz.2 (A.trans hb)⟩};{have h4:=Jc bt;have hz:=Ih h4.1 h4.2 l1 l1';exact⟨λhb=>hz.1 (A.trans hb),λhb=>hz.2 (A.trans hb)⟩};{have cy:=Iw bt;have hz:=CG cy.1 cy.2 l1 l1';exact⟨λhb=>hz.1 (by rw[A,hb];rfl),λhb=>hz.2 (by rw[A,hb];rfl)⟩}};have b4:ah+ab=0->∀q,w=T q->∀l2 l2',¬Ay l q Q l2/\¬Ar l q K l2':=λhz q o l2 l2'=>by{obtain⟨S,_⟩|⟨S,k⟩|⟨_,_,as⟩:=aB;{dsimp only[ah]at hz;clear*- hz S;omega};{rw[o]at k;cases k;have af:=be (by clear*- hz;omega:ab=0) S;obtain⟨bf,U⟩:=bQ (by clear*- af;omega);have aY:=aM S bf;dsimp only[f];rw[Vv (by simp[bf])];obtain⟨dV,hq1',bt⟩:=aR aY;rw[U]at af;obtain⟨rfl,hh⟩|rfl:=af;exact HA (Jb bt) (dz aY rfl hh) (a4 bL dV hq1' Q) l2 l2';{have h4:=Jc bt;exact Ig h4.1 h4.2 l2 l2'}};{obtain rfl|⟨k,V,h6⟩:=as;cases o;rw[o]at k;cases k;have bh:=FI (h6▸(aR V).2.2);exact⟨(bh Q l2).2,(bh K l2').1⟩}};have b9:X+ae=0->∀q,aG=T q->∀l1 l1',¬Ay l q l1 (!t.2 q)/\¬Ar l q l1' (t.2 q):=λhz q o l1 l1'=>by{obtain⟨S,k⟩|⟨S,k⟩|⟨_,_,as⟩:=aI;{rw[o]at k;cases k;have af:=UU.mp (be (by clear*- hz;omega:X=0) S);exact(cu (Vp.mp af.2) l1 l1').1 (by cases h':t.1;rfl;simp[h']at af)};{rw[o]at k;cases k;have af:=be (by clear*- hz;omega:ae=0) S;exact(bm (b:=Q) S (af.imp id λ⟨hf,h⟩=>⟨by cases h':t.1;rfl;simp[h']at hf,h⟩) l1 l1').1 rfl};{obtain rfl|⟨k,V,h6⟩:=as;cases o;rw[o]at k;cases k;have bh:=FJ (h6▸(bJ V).2.2);exact⟨(bh l1 (!t.2 z)).2,(bh l1' (t.2 z)).1⟩}};have b7:ad+ac=0->∀q,w=T q->∀l2 l2',¬Ar l q Q l2/\¬Ay l q K l2':=λhz q o l2 l2'=>by{obtain⟨S,k⟩|⟨S,k⟩|⟨_,_,as⟩:=aB;{rw[o]at k;cases k;have dH:w1=4:=Vp.mp (be (by clear*- hz;omega:ad=0) S);have h4:=Du (dH▸(y (by clear*- dH;omega)).2.2);exact Dl h4.1 h4.2 l2 l2'};{rw[o]at k;cases k;have cy:=be (by clear*- hz;omega:ac=0) S;obtain⟨bf,U⟩:=bQ (by clear*- cy;omega);have dv:q1=10:=by{rw[U]at cy;exact cy};dsimp only[f];rw[Vv (by simp[bf])];have dI:=Iw (dv▸(aR (aM S bf)).2.2);exact Dl dI.1 dI.2 l2 l2'};{obtain rfl|⟨k,V,h6⟩:=as;cases o;rw[o]at k;cases k;have bh:=FI (h6▸(aR V).2.2);exact⟨(bh Q l2).1,(bh K l2').2⟩}};have b8:O+Y=0->∀q,aG=T q->Lt l t g q qrev:=λhz q o=>by{obtain⟨S,k⟩|⟨S,k⟩|⟨_,_,as⟩:=aI;{rw[o]at k;cases k;by_cases aS:G=1/\aK=Q/\(q1=5\/q1=6)/\qrev=K;{right;have cl:t.1=Q:=(UU.mp (UU.mp aS.2.1).1).1;have bo:w3=2:=Vp.mp (UU.mp aS.2.1).2;refine⟨rfl,aS.2.2.2,?_⟩;by_cases cj:l g Ab Aa;{right;have dF:=of_decide_eq_false aS.2.2.2;have di:t.2 g=Q:=by{cases h':t.2 g;exact Vx ⟨cj,λhf=>by rw[h']at hf;exact Uk hf⟩ dF;rfl};exact⟨cj,di,λs1 s2 h=>dF ⟨cj,λ_=>⟨s1,s2,h⟩⟩⟩};{exact Uf (Ii cl (GA (bo▸(aa (by clear*- bo;omega)).2.2)) cj)}};{left;have ed:G=0:=by{have eu:O=0:=(by clear*- hz;omega);dsimp only[O]at eu;rwa[Vv aS]at eu};have af:=UU.mp (be ed S);exact λl1 l1'=>(cu (Vp.mp af.2) l1 l1').2 af.1}};{left;rw[o]at k;cases k;have af:=be (by clear*- hz;omega:Y=0) S;exact λl1 l1'=>(bm (b:=K) S (af.imp (λ⟨hf,h⟩=>⟨by cases h':t.1;rfl;simp[h']at hf,h⟩) id) l1 l1').2 rfl};{left;obtain rfl|⟨k,V,h6⟩:=as;cases o;rw[o]at k;cases k;have bh:=FJ (h6▸(bJ V).2.2);exact λl1 l1'=>⟨(bh l1 (!t.2 z)).1,(bh l1' (t.2 z)).2⟩}};have aA:qrev=K->aG=T g->t.2 g=Q->(∀s1 s2,¬l g (s1,Q) (s2,K))->w≠T g:=by{intro _ h3 di dl h1;obtain⟨m3,hm3',et,eD⟩:=Ep (bK g h3);obtain⟨m1,hm1',A,eH⟩|⟨s1,s2,hs⟩:=cX g h1;{obtain⟨s1,s2,hs⟩:=CC (al▸aQ) hm1' hm3' A et eH (by rw[eD,di];rfl);exact dl s1 s2 (by rwa[<-al]at hs)};{exact dl s1 s2 hs}};have aV:(pt'.B0.card:ℤ)-((pt'.A0∪pt'.AB).card:ℤ) <= (aq.B0.card:ℤ)-((aq.A0∪aq.AB).card:ℤ)+(ah+ab:ℕ)+(X+ae:ℕ):=En aq pt' a6 bi hlu_q' hlv_q' (λhz q o=>have h:=b4 hz q o (bs q) (t.2 q); ⟨λhB=>by have hq:=(pt'.of_B0 hB).2;rw[hlu_q' q o]at hq;exact h.1 hq.2,λhA=>h.2 (aq.of_Am hA).2.2⟩) (λhz q o=>have h:=b9 hz q o (bW q) K; ⟨λhB=>by have hq:=(pt'.of_B0 hB).2;rw[hlv_q' q o]at hq;exact h.1 hq.2,λhA=>h.2 (aq.of_Am hA).2.2⟩);have a2:(pt'.A0.card:ℤ)-((pt'.B0∪pt'.AB).card:ℤ) <= (aq.A0.card:ℤ)-((aq.B0∪aq.AB).card:ℤ)+(ad+ac:ℕ)+(O+Y:ℕ):=Eo aq pt' a6 bi hlu_q' hlv_q' (λhz q o=>have h:=b7 hz q o (bs q) (t.2 q); ⟨λhA=>by have hq:=(pt'.of_A0 hA).2;rw[hlu_q' q o]at hq;exact h.1 hq.2,λhB=>h.2 (aq.of_Bm hB).2.2⟩) (λhz q o=>Eu (q1s:=Uj) (q3s:=Uj) aQ al pt' aq a6 hlv_q' (λ_ _ _=>rfl) (λ_ _ _=>rfl) bK (λhw=>(y hw).2.2) aJ (λ_ h=>by cases h) aA rfl (by rw[o];exact Option.some_ne_none _) o (b8 hz q o));have a9:(aq.B0.card:ℤ)-((aq.A0∪aq.AB).card:ℤ)<=bR:=cD;have a8:(aq.A0.card:ℤ)-((aq.B0∪aq.AB).card:ℤ)<=bX:=cO;have cn:=aB.imp id (λh=>h.imp (λx=>x.1) (λx=>And.intro x.1 x.2.1));have cr:=aI.imp id (λh=>h.imp (λx=>x.1) (λx=>And.intro x.1 x.2.1));let bv:=GN hn aD bT b0 aQ al ag dh aq pt' a9 a6 bi hlu_q' hlv_q' aJ (λhw=>(aa hw).2.2) a5 b4 b9 (λ_ hs=>DK (wQs:=ah) (w10:=ab) (aC.2.2.2.2 bc) hs id (λh=>by simp[ab,h]) cn) (λ_ hs=>DK (wQs:=X) (w10:=ae) (aH.2.2.2.2 ba) hs (λh=>by simp[X,h]) (λh=>by simp[ae,h]) cr) p0 bV b6 cV cv;have he0r':I Ur i0=Bb (I (J tr) i0) t.1 (t.2 i0):=aj;have he1r':I Ur i1=Bb (I (J tr) i1) t.1 (t.2 i1):=ai;have cL:tr.length<=3*n\/∃dO:ℤ,(pt'.B0.card:ℤ)-((pt'.A0∪pt'.AB).card:ℤ)<=dO/\(c0:ℤ)*(dO+dr.toNat-e.sh.toNat)+e.d+ao.d<=12:=by{obtain c7|aN|⟨_,aL⟩:=eq;{let ch:=bR+ah+ab+X+ae;have h:((e.d+ao.d:ℕ):ℤ)+c0*(ch+dr.toNat-e.sh.toNat)<=12:=c7;exact Ae ⟨ch,by clear*- aV a9;dsimp only[ch];push_cast at aV ⊢;linarith,by clear*- h;push_cast at h ⊢;linarith⟩};{exact bv _ _ aN (BO ..) (BO ..) (B9 ag y aN.1) (by have h:=aN.2.1;rw[<-he0r',<-he1r']at h;exact he0r'▸he1r'▸B9 ag au h)};{exact bv _ _ aL (BO ..) (DR ..) (B9 ag y aL.1) (by have h:=aL.2.1;rw[<-he0r',<-he1r']at h;exact he0r'▸he1r'▸Eh ag au h)}};let aF {im imo:Fin n} (hne_m:im≠imo) {am:L} {cP:ℕ} (pm:VJ n l Q) (hpmt:pm.tid=im) (hpma:pm.kind.activeBit=T am) (hpmna:pm.kind.isAlt=K) (hpmc:pm.kind.cost=cP) (hcP_pos:1<=cP) (hW2m:(univ.erase im).erase imo=W2):=GM hn aD bT b0 aQ al hne_m (c1:=c1) aq pt' hW2m a8 a6 bi hlu_q' hlv_q' bK (λhw=>(y hw).2.2) aJ (λhw=>(aa hw).2.2) a5 b7 b8 aA rfl (λ_ hs=>DK (wQs:=ad) (w10:=ac) (aC.2.2.2.2 bc) hs (λh=>by simp[ad,h]) (λh=>by simp[ac,h]) cn) (λ_ hs=>DK (wQs:=O) (w10:=Y) (aH.2.2.2.2 ba) hs (λh=>by simp[O,G,h]) (λh=>by simp[Y,h]) cr) pm hpmt hpma hpmna hpmc hcP_pos;have cB:tr.length<=3*n\/∃dW:ℤ,(pt'.A0.card:ℤ)-((pt'.B0∪pt'.AB).card:ℤ)<=dW/\(c1:ℤ)*(dW+e.sh.toNat-dr.toNat)+e.d+ao.d<=12:=by{have bA:w1≠0->bF≠i1/\bF≠i0/\Av l bF w1:=λhw=>by{obtain⟨h1,h2,h3⟩:=y hw;exact⟨h2,h1,h3⟩};have bz:w3≠0->g≠i1/\g≠i0/\Av Ur g w3:=λhw=>by{obtain⟨h1,h2,h3⟩:=au hw;exact⟨h2,h1,h3⟩};have cm:(univ.erase i1).erase i0=W2:=Finset.erase_right_comm;obtain c7|aN|aL|⟨ew,dC⟩:=eg;{let ch:=bX+ad+ac+O+Y;have h:((e.d+ao.d:ℕ):ℤ)+c1*(ch+e.sh.toNat-dr.toNat)<=12:=c7;exact Ae ⟨ch,by clear*- a2 a8;dsimp only[ch];push_cast at a2 ⊢;linarith,by clear*- h;push_cast at h ⊢;linarith⟩};{exact aF ag.symm p1 bu bx cc bY (by clear*- cx;omega) cm _ _ aN (BO ..) (BO ..) (B9 ag.symm bA aN.1) (by have h:=aN.2.1;rw[<-he0r',<-he1r']at h;exact he0r'▸he1r'▸B9 ag.symm bz h)};{exact aF ag.symm p1 bu bx cc bY (by clear*- cx;omega) cm _ _ aL (DR ..) (BO ..) (Eh ag.symm bA aL.1) (by have h:=aL.2.1;rw[<-he0r',<-he1r']at h;exact he0r'▸he1r'▸B9 ag.symm bz h)};{let em:VJ n l Q:=⟨i0,.pres1 (!a0),(BY i0 Q (!a0)).mp ew⟩;have ep:∀{s:VL},(BI b3 (xor (!a0) (t.2 i0)) (if !t.1 then c1 else c0) w3 bZ).ok=Q->s=BI b3 (xor (!a0) (t.2 i0)) (if !t.1 then c1 else c0) w3 bZ->VO Ur i0 i1 s.d s.sh (xor (!a0) (t.2 i0)) s.ol (if s.twQs=1 then T g else Uj) K K K:=λeJ hs=>by{subst hs;simpa[aj,ai]using B9 ag au (by simpa[aj,ai]using eJ)};obtain ci|ce:=dC;exact aF ag em rfl rfl rfl rfl (Nat.le_refl 1) rfl _ _ ci (DR ..) (BO ..) (Eh ag y ci.1) (ep ci.2.1 rfl);exact aF ag em rfl rfl rfl rfl (Nat.le_refl 1) rfl _ _ ce (BO ..) (BO ..) (B9 ag y ce.1) (ep ce.2.1 rfl)}};obtain ca|⟨dO,d8,ef⟩:=cL;exact ca;obtain ca|⟨dW,ec,ei⟩:=cB;exact ca;have dB:e.freeOpp=Q->∀b1:Ub n,(∀j∈b1,j≠i0/\j≠i1/\bW j≠bs j/\l j (!e.sh,bW j) (!e.sh,bs j))->∃tr1',H l (K,D) tr1' (e.sh,Ad b1 bs bW)/\tr1'.length=e.d+b1.card:=λhf b1 hS=>by{cases cA:e.sh;simpa[cA]using dn (by simp[cA,hf]) b1 bs (by simpa[cA]using hS);simpa[cA]using dp (by simp[cA,hf]) b1 bs (by simpa[cA]using hS)};exact HW hn aD bT b0 ag bV b6 cV cv (by clear*- dh;omega) bu bx cc bY (by clear*- cx;omega) d4 dX er ea d9 dK en eb dB (λhf b1 hS=>cz hf b1 bW hS) pt' d8 ec ef ei eG dT}
lemma HE{n:ℕ}(hn:5<=n){P:Z n}{s0 t:Uh n}{tr:VI n}(ab:An P s0 t tr)(aN:s0.1=false)(O:s0.2=D){p:Fin n}{a:L}(bE:Ak (J tr p) false a)(bX:Ak (J tr p) true a)(bo:∀i d,¬Af (J tr i) d)(_hmin_c0:¬Ai (J tr p) false a->∀i a',¬Ai (J tr i) false a')(_hmin_c1:¬Ai (J tr p) true a->∀i a',¬Ai (J tr i) true a'):tr.length<=3*n:=by{classical let e:=J tr;let cg:=univ.erase p;have aS:s0=(false,D):=Vm aN O;have bM:=Ap ab.1;obtain⟨pt⟩:=F8 (P:=e) cg (D) t.2 (λj _ aU=>AK (by simpa[O]using AM bM j) aU);obtain⟨cd,a6,bk,aT,a1,aJ⟩:=FV bE;obtain⟨b4,bb,bp,aG,bf,aR⟩:=FV bX;obtain bN|⟨aE,ay⟩:=IJ hn ab aN O bE bX bo a6 bk aT aJ bb bp aG aR pt;exact bN;let aa:=cd.kind.cost;let Y:=b4.kind.cost;(have b6:1<=aa/\aa<=2:=⟨by cases hk:cd.kind<;>simp[aa,hk,PumpKind.cost],a1⟩);(have b8:1<=Y/\Y<=2:=⟨by cases hk:b4.kind<;>simp[Y,hk,PumpKind.cost],bf⟩);let w:Prop:=t.2 p=true/\¬e p Ab Ac/\¬e p Ui Aa/\e p Ab Aa;let z:Prop:=t.2 p=true/\¬e p Ab Ac/\¬e p Ui Aa/\e p Ui Ac;let f:ℕ := if aa=1 then 1 else if w then 1 else 0;let g:ℕ := if Y=1 then 1 else if t.1=true/\z then 2 else 0;obtain⟨mp,be,bF,bW⟩:=Es bE;obtain⟨ae,R,ap⟩:=Va be;obtain⟨aC,bI,aA⟩:=Ax.mp (ap▸ab.1);have a3:aC.2 p=a:=by{obtain⟨_,ai,_,_⟩:=aA;rw[<-bF,ai,bW]};have A:∀x∈ae,x∈tr:=λx hx=>by{rw[ap];simp[hx]};have af:∀x∈mp::R,x∈tr:=λx hx=>by{rw[ap];exact VB ae hx};have ag:∀{s1 s2:Uh n}{tr':VI n},H e s1 tr' s2->s1.2 p≠s2.2 p->¬e p (s1.1,s1.2 p) (s2.1,s2.2 p)->2<=tr'.length:=λ{s1 s2 tr'} ht aU cu=>by{obtain _|⟨m,_|⟨m2,ms⟩⟩:=tr';exact Vx (Vw (λst:Uh n=>st.2 p) ht) aU;{obtain⟨cp,ai,ce,a5⟩:=ht;have bi:m.tid=p:=by{by_contra h;exact aU ((Vw (λst:Uh n=>st.2 p) a5).symm.trans (by simp[Ag,Function.update_of_ne (Vo h)])).symm};have cb:m.l2=s2.2 p:=by{simpa[Ag,bi]using Vw (λst:Uh n=>st.2 p) a5};have cf:m.s2=s2.1:=Vw Prod.fst a5;exact(cu (by rw[bi,<-cp,<-ai,bi,cf,cb]at ce;exact ce)).elim};{simp}};have bh:∃(su:L)(lu:Ua n)(k:VI n)(o:Ug (Fin n)),H e (false,D) k (su,lu)/\lu p=a/\k.length<=3/\(∀j,j≠p->T j≠o->lu j=false)/\(∀j,j≠p->∃ch,AP e j (lu j) ch (aC.2 j))/\(∀q,o=T q->q≠p/\lu q=true)/\(a=false->k.length=0/\su=false/\o=Uj)/\(a=true->¬e p Ab Ac->e p Ab Aa->k.length=1/\su=true/\o=Uj)/\(o.isSome=true->2<=k.length)/\(2<=k.length->a=true/\¬e p Ab Ac/\¬e p Ab Aa/\∀su':L,e p Ui (su',true)->∃tr1':VI n,tr1'.length=k.length/\H e (false,D) tr1' (su',lu)):=by{have aP:=AT (Au A) (Ap bI);cases ha:a;{exact⟨false,D,[],Uj,rfl,rfl,by simp,λ_ _ _=>rfl,λj _=>⟨AN j ae,by simpa[O]using AM aP j⟩,(λ_ h=>by cases h),λ_=>⟨rfl,rfl,rfl⟩,Uk,by simp,by simp⟩};{have az:(∃b,e p Ab (b,true)/\(b=false\/¬e p Ab Ac))\/(¬e p Ab Ac/\¬e p Ab Aa):=by{by_cases aX:e p Ab Ac;exact Uf ⟨false,aX,Uf rfl⟩;by_cases ao:e p Ab Aa;exact Uf ⟨true,ao,Ae aX⟩;exact Ae ⟨aX,ao⟩};obtain⟨b,he,hb⟩|⟨aX,ao⟩:=az;{exact⟨b,update (D) p true,[⟨p,false,false,b,true⟩],Uj,⟨rfl,rfl,he,rfl⟩,by simp,by simp,λj G _=>by simp[Function.update_of_ne G],λj G=>⟨AN j ae,by simpa[O,Function.update_of_ne G]using AM aP j⟩,(λ_ h=>by cases h),Uk,λ_ hn _=>by cases b;exact Vx he (by simpa using hn);exact⟨rfl,rfl,rfl⟩,by simp,by simp⟩};{obtain⟨r1,a7,cy⟩:=H6 bI (ha▸a3);have htr1':H e (false,D) r1.t (r1.s,r1.l):=by{rw[<-aS];exact AT (Au A) r1.vt};have aM:2<=r1.t.length:=ag htr1' (by simp[r1.lp]) (by dsimp only;rw[r1.lp];cases r1.s;exact aX;exact ao);exact⟨r1.s,r1.l,r1.t,r1.q,htr1',r1.lp,r1.le,λj G co=>by simpa[O]using r1.nq j G co,λj G=>by obtain⟨ch,hc⟩:=a7 j G;exact⟨ch,Dq (Au A j) hc⟩,λq hq=>by obtain⟨h1,h2,_⟩:=r1.hq q hq;exact⟨h1,by simpa[O]using h2⟩,Uk,λ_ _ h=>Vx h ao,λ_=>aM,λ_=>⟨rfl,aX,ao,λsu' hsu' => (cy aM).2 e (Au A) su' (by simpa[aN,O]using hsu') |> λ⟨tr1',h1,h2⟩=>⟨tr1',h1,(Vw (λs=>H e s tr1' (su',r1.l)) aS).mp h2⟩⟩⟩}}};have a2:∃(sv:L)(lv:Ua n)(r:VI n)(y:Ug (Fin n)),H e (sv,lv) r t/\lv p=a/\r.length<=3/\(∀j,j≠p->T j≠y->lv j=t.2 j)/\(∀j,j≠p->∃ch,AP e j (aC.2 j) ch (lv j))/\(∀q,y=T q->q≠p/\lv q=!t.2 q)/\(t.2 p=a->r.length=0/\sv=t.1/\y=Uj)/\(t.2 p≠a->¬e p (t.1,a) (t.1,t.2 p)->e p (!t.1,a) (t.1,t.2 p)->r.length=1/\sv=!t.1/\y=Uj)/\(y.isSome=true->2<=r.length)/\(2<=r.length->t.2 p≠a/\e p (sv,a) (!t.1,t.2 p)):=by{have as:=AT (Au af) (Ap aA);by_cases aW:t.2 p=a;{exact⟨t.1,t.2,[],Uj,rfl,aW,by simp,λ_ _ _=>rfl,λj _=>⟨AN j (mp::R),AM as j⟩,(λ_ h=>by cases h),λ_=>⟨rfl,rfl,rfl⟩,λh=>Vx aW h,by simp,by simp⟩};{have az:(∃b,e p (b,a) (t.1,t.2 p)/\(b=t.1\/b=!t.1))\/(¬e p (t.1,a) (t.1,t.2 p)/\¬e p (!t.1,a) (t.1,t.2 p)):=by{by_cases bC:e p (t.1,a) (t.1,t.2 p);exact Uf ⟨t.1,bC,Uf rfl⟩;by_cases a0:e p (!t.1,a) (t.1,t.2 p);exact Uf ⟨!t.1,a0,Ae rfl⟩;exact Ae ⟨bC,a0⟩};obtain⟨b,he,hb⟩|⟨bC,a0⟩:=az;{exact⟨b,update t.2 p a,[⟨p,b,a,t.1,t.2 p⟩],Uj,⟨rfl,by simp,he,by ext j;rfl;simp only[Ag,update];split_ifs with hj;subst hj;rfl;rfl⟩,by simp,by simp,λj G _=>by simp[Function.update_of_ne G],λj G=>⟨AN j (mp::R),by rw[Uv G];exact AM as j⟩,(λ_ h=>by cases h),λh=>Vx h aW,λ_ hn _=>hb.elim (λh=>Vx (h▸he) hn) (λh=>⟨rfl,h,rfl⟩),by simp,by simp⟩};{obtain⟨r3,bq,ct⟩:=H6 (Bk aA) a3;have U:∀i u v,Aq (J ((mp::R).reverse.map AX)) i u v->e i u v:=λi u v h=>by{dsimp only[Aq]at h;rw[DW]at h;exact Au af i u v h};have htr3':H e (r3.s,r3.l) (r3.t.reverse.map AX) t:=AT U (Bk r3.vt);have hge2':2<=(r3.t.reverse.map AX).length:=ag htr3' (by dsimp only;rw[r3.lp];exact Vo aW) (by dsimp only;rw[r3.lp];by_cases h:r3.s=t.1;rw[h];exact bC;rw[Bi h];exact a0);have aM:2<=r3.t.length:=by{simpa using hge2'};exact⟨r3.s,r3.l,r3.t.reverse.map AX,r3.q,htr3',r3.lp,by simpa using r3.le,r3.nq,λj G=>by obtain⟨ch,hc⟩:=bq j G;exact⟨ch.reverse.map AX,Dq (U j) (EU hc)⟩,λq hq=>⟨(r3.hq q hq).1,(r3.hq q hq).2.1⟩,λh=>Vx h aW,λ_ _ h=>Vx h a0,λ_=>hge2',λ_=>⟨aW,U p (r3.s,a) (!t.1,t.2 p) (ct aM).1⟩⟩}}};obtain⟨su,lu,k,o,b0,cc,bS,aO,a7,aj,bl,bD,bc,aQ⟩:=bh;obtain⟨sv,lv,r,y,bG,bd,bK,aI,bq,ak,aB,bx,br,bz⟩:=a2;let q1:ℕ := if o.isSome then 1 else 0;let q3:ℕ := if y.isSome then 1 else 0;obtain⟨pt'⟩:=F8 (P:=e) cg lu lv (λj hj aU=>by{have G:=(Um.mp hj).1;obtain⟨c1,an⟩:=a7 j G;obtain⟨c3,cs⟩:=bq j G;exact AK (CT an cs) aU});have a8:(pt'.B0.card:ℤ)-((pt'.A0∪pt'.AB).card:ℤ)<=(f:ℤ)+q1+q3:=by{have hd:=En (w1:=q1) (w3:=q3) pt pt' (λj hj=>aO j (Um.mp hj).1) (λj hj=>aI j (Um.mp hj).1) (λq hq=>(aj q hq).2) (λq hq=>(ak q hq).2) (λhz q hq=>by simp[q1,hq]at hz) (λhz q hq=>by simp[q3,hq]at hz);have:pt.B0.card<=(pt.A0∪pt.AB).card+f:=aE;omega};have ba:(pt'.A0.card:ℤ)-((pt'.B0∪pt'.AB).card:ℤ)<=(g:ℤ)+q1+q3:=by{have hd:=Eo (w1:=q1) (w3:=q3) pt pt' (λj hj=>aO j (Um.mp hj).1) (λj hj=>aI j (Um.mp hj).1) (λq hq=>(aj q hq).2) (λq hq=>(ak q hq).2) (λhz q hq=>by simp[q1,hq]at hz) (λhz q hq=>by simp[q3,hq]at hz);have:pt.A0.card<=(pt.B0∪pt.AB).card+g:=ay;omega};have bt:∀(su':L)(tr1':VI n),H e (false,D) tr1' (su',lu)->tr1'.length=k.length -> (aa:ℤ)*((f:ℤ)+q1+q3+sv.toNat-su'.toNat)+k.length+r.length<=11 -> (Y:ℤ)*((g:ℤ)+q1+q3+su'.toNat-sv.toNat)+k.length+r.length<=11 -> tr.length<=3*n:=λsu' tr1' htr1' hlen1' cB cC => Hy hn ab aN O a6 bk aT a1 bb bp aG bf htr1' bG cc bd (hlen1'.symm▸bS) bK pt' a8 ba (by rwa[hlen1']) (by rwa[hlen1']);(have cn:q1<=1:=by{dsimp only[q1];split_ifs<;>omega});(have cm:q3<=1:=by{dsimp only[q3];split_ifs<;>omega});have bQ:k.length<=1->q1=0:=λh=>by{dsimp only[q1];split_ifs with hs;exfalso;have:=bc hs;omega;rfl};have bU:r.length<=1->q3=0:=λh=>by{dsimp only[q3];split_ifs with hs;exfalso;have:=br hs;omega;rfl};by_cases S:(aa:ℤ)*((f:ℤ)+q1+q3+sv.toNat-su.toNat)+k.length+r.length<=11 /\ (Y:ℤ)*((g:ℤ)+q1+q3+su.toNat-sv.toNat)+k.length+r.length<=11;exact bt su k b0 rfl S.1 S.2;{(have X:∀(b1 b2:L),(2:ℤ)*((0:ℕ)+q1+q3+b1.toNat-b2.toNat)+k.length+r.length>11->2<=k.length/\2<=r.length/\b2=false/\b1=true:=λb1 b2 aV=>by{(have h1:2<=k.length:=by{by_contra h;have:=bQ (by omega);cases b1<;>cases b2<;>simp at aV<;>omega});(have h3:2<=r.length:=by{by_contra h;have:=bU (by omega);cases b1<;>cases b2<;>simp at aV<;>omega});cases b1<;>cases b2<;>simp at aV<;>first|exact⟨h1,h3,rfl,rfl⟩|omega});(have bJ:∀(c bL:ℕ)(b1 b2:L),c=1->bL=1->¬((c:ℤ)*((bL:ℤ)+q1+q3+b1.toNat-b2.toNat)+k.length+r.length>11):=λc bL b1 b2 hc hm aV=>by{rw[hc,hm]at aV;cases b1<;>cases b2<;>simp at aV<;>omega});by_cases h1:(aa:ℤ)*((f:ℤ)+q1+q3+sv.toNat-su.toNat)+k.length+r.length>11;({have aD:aa≠1:=λh=>bJ aa f sv su h (by simp[f,h]) h1;have bj:aa=2:=by{omega};(have cx:¬w:=λhA=>by{have hm:f=1:=by{simp[f,aD,hA]};rw[bj,hm]at h1;cases ha:a;({obtain⟨ai,aZ,av⟩:=bl ha;rw[ai,aZ,show q1=0 by simp[q1,av]]at h1;cases sv<;>simp at h1<;>omega});{obtain⟨ai,aZ,av⟩:=bD ha hA.2.1 hA.2.2.2;obtain⟨a9,_,au⟩:=aB (hA.1.trans ha.symm);rw[ai,a9,aZ,show q1=0 by simp[q1,av],show q3=0 by simp[q3,au]]at h1;cases sv<;>simp at h1}});have bu:f=0:=by{simp[f,aD,cx]};rw[bj,bu]at h1;obtain⟨bR,_,_,V⟩:=X sv su h1;obtain⟨al,_,bs,ar⟩:=aQ bR;have ci:e p Ui Aa:=by{obtain h1'|bn|a4:=bE;exact Vx (aJ h1') aD;rw[al]at bn;exact Vx bn.2 bs;rw[al]at a4;exact a4.2};obtain⟨tr1',hlen1',htr1'⟩:=ar true ci;refine bt true tr1' htr1' hlen1' (by rw[V,bu,bj];simp;omega) ?_;by_cases an:Y=1;rw[V,an,show g=1 by simp[g,an]];simp;omega;by_cases hB:t.1=true/\z;exfalso;have:=(aB (hB.2.1.trans al.symm)).1;omega;rw[V,show Y=2 by omega,show g=0 by simp[g,an,hB]];simp;omega});{have h2:(Y:ℤ)*((g:ℤ)+q1+q3+su.toNat-sv.toNat)+k.length+r.length>11:=by{by_contra hle;exact S ⟨by omega,by omega⟩};have an:Y≠1:=λh=>bJ Y g su sv h (by simp[g,h]) h2;have bm:Y=2:=by{omega};(have cv:¬(t.1=true/\z):=λhB=>by{have hm:g=2:=by{simp[g,an,hB.1,hB.2]};rw[bm,hm]at h2;cases ha:a;{obtain⟨ai,aZ,av⟩:=bl ha;have bH:q1=0:=by{simp[q1,av]};by_cases ao:e p Ab Aa;{obtain⟨a9,V,au⟩:=bx (by rw[hB.2.1,ha];decide) (by rw[hB.1,ha,hB.2.1];exact hB.2.2.2.1) (by rw[hB.1,ha,hB.2.1];exact ao);rw[hB.1]at V;rw[ai,a9,aZ,V,bH,show q3=0 by simp[q3,au]]at h2;simp at h2};{have b9:2<=r.length:=ag bG (by dsimp only;rw[bd,ha,hB.2.1];decide) (by dsimp only;rw[bd,ha,hB.1,hB.2.1];cases sv;exact ao;exact hB.2.2.2.1);have ax:=(bz b9).2;rw[ha,hB.1,hB.2.1]at ax;have bP:sv=true:=by{cases h:sv;rw[h]at ax;exact Vx ax hB.2.2.1;rfl};rw[ai,aZ,bP,bH]at h2;simp at h2;omega}};{obtain⟨a9,V,au⟩:=aB (hB.2.1.trans ha.symm);rw[hB.1]at V;rw[a9,V,show q3=0 by simp[q3,au]]at h2;cases su<;>simp at h2<;>omega}});have bu:g=0:=by{simp[g,an,cv]};rw[bm,bu]at h2;obtain⟨bR,_,V,_⟩:=X su sv h2;obtain⟨al,b7,bs,ar⟩:=aQ bR;have ca:e p Ui Ac:=by{obtain h1'|bn|a4:=bX;exact Vx (aR h1') an;rw[al]at bn;exact bn.2;rw[al]at a4;exact Vx a4.2 b7};obtain⟨tr1',hlen1',htr1'⟩:=ar false ca;refine bt false tr1' htr1' hlen1' ?_ (by rw[V,bu,bm];simp;omega);by_cases aD:aa=1;rw[V,aD,show f=1 by simp[f,aD]];simp;omega;by_cases hA:w;exact Vx hA.2.2.2 bs;rw[V,show aa=2 by omega,show f=0 by simp[f,aD,hA]];simp;omega}}}
lemma DS{n:ℕ}{b:Z n}{i:Fin n}{d a:L}{c:ℕ}(k:Ak (b i) d a)(g:c=1->Ai (b i) d a)(e:c=2->¬Ai (b i) d a):(c=1->C1 (I b i) d a=Q)/\(c=2->C1 (I b i) d a=K/\(HJ (I b i) d a=Q\/HK (I b i) d a=Q)):=⟨λh=>(BY i d a).mpr (g h),λh=>⟨D1 λf=>e h ((BY i d a).mp f),k.elim (λf=>Vx f (e h)) (λj=>j.imp (EA i d a).mpr (EB i d a).mpr)⟩⟩
lemma I2{n:ℕ}(hn:5<=n){P:Z n}{s0 t:Uh n}{tr:VI n}(v:An P s0 t tr)(av:s0.1=K)(ao:s0.2=D)(h0:∃i,AO (J tr i) K)(h1:∃i,AO (J tr i) Q)(b7:∀g<4096,Bx g=Q)(b1:∀g<4096,BE g=Q)(bR:∀g<4096,Bw g=Q)(ag:∀m c0 c1 ts a0 a1 tl0 tl1,CS m c0 c1 ts->CH m c0 c1 ts a0 a1 tl0 tl1=Q):tr.length<=3*n:=by{classical let e:=J tr;have ay:s0=(K,D):=Vm av ao;have am:H e (K,D) tr t:=by{have:=Ap v.1;rwa[ay]at this};have bJ:=@D1;have a2:∀{U':Z n}(i:Fin n)(d:L),¬Af (U' i) d->Ch (I U' i) d=K:=λi d h=>bJ λx=>h ((Fg i d).mp x);have U:∀{U':Z n}(i:Fin n)(d a:L),¬Ai (U' i) d a->C1 (I U' i) d a=K:=λi d a h=>bJ λx=>h ((BY i d a).mp x);have aB:∀{U':Z n}(i:Fin n)(d a:L),¬Ak (U' i) d a->Cg (I U' i) d a=K:=λi d a h=>bJ λx=>h ((JX i d a).mp x);by_cases ah:∀i d a,¬Ak (e i) d a;{obtain⟨O,⟨a0,af⟩|aq⟩:=h0;exact Vx af (ah O K a0);obtain⟨G,⟨a1,aj⟩|an⟩:=h1;exact Vx aj (ah G Q a1);exact GS hn v ay ah aq an};by_cases be:∃O G a1,O≠G/\Af (e O) K/\Ak (e G) Q a1;{obtain⟨O,G,a1,R,aq,aj⟩:=be;exact Dg hn v ao R aq aj};by_cases aN:∃O G a0,O≠G/\Ak (e O) K a0/\Af (e G) Q;{obtain⟨O,G,a0,R,af,an⟩:=aN;exact Fm hn v ao R af an};by_cases bs:∃O G,O≠G/\Af (e O) K/\Af (e G) Q;{obtain⟨O,G,R,aq,an⟩:=bs;push Not at ah be aN;obtain⟨j,d,a,hp⟩:=ah;cases d;{by_cases bC:j=G;subst bC;exact Dv hn v ay R aq an (Uf ⟨a,hp⟩);exact Vx an (aN j G a bC hp)};{by_cases bD:j=O;subst bD;exact Dv hn v ay R aq an (Ae ⟨a,hp⟩);exact Vx hp (be O j a (Vo bD) aq)}};by_cases h3:∃p,AO (e p) K/\AO (e p) Q/\∀j≠p,¬AO (e j) K/\¬AO (e j) Q;{obtain⟨p,af,aj,bI⟩:=h3;exact FA hn v av ao af aj bI b7 b1 bR};push Not at be aN bs;have aK:∀{U':Z n}{d:L}{S:Fin n->Prop},(∃i,S i/\∃a,Ak (U' i) d a)->∃i a c,S i/\(c=1\/c=2)/\Ak (U' i) d a/\(c=1->Ai (U' i) d a)/\(c=2->∀j,S j->∀a',¬Ai (U' j) d a'):=λ{U' d S} b2=>by{by_cases h1:∃j,S j/\∃a,Ai (U' j) d a;{obtain⟨i,hS,a,hp⟩:=h1;exact⟨i,a,1,hS,Uf rfl,Uf hp,λ_=>hp,by omega⟩};{push Not at h1;obtain⟨i,hS,a,hp⟩:=b2;exact⟨i,a,2,hS,Ae rfl,hp,by omega,λ_=>h1⟩}};have a7:∀{P':Z n}{s0' t':Uh n}{tr':VI n},An P' s0' t' tr'->s0'.1=K->(s0'.2=D)->(∃i,AO (J tr' i) K)->(∃i,AO (J tr' i) Q)->(∃p,Af (J tr' p) K)->(∀O G a1,O≠G->Af (J tr' O) K->¬Ak (J tr' G) Q a1)->(∀O G a0,O≠G->Ak (J tr' O) K a0->¬Af (J tr' G) Q)->(∀O G,O≠G->Af (J tr' O) K->¬Af (J tr' G) Q)->(∀p,AO (J tr' p) K->AO (J tr' p) Q->∃j,j≠p/\(AO (J tr' j) K\/AO (J tr' j) Q))->tr'.length<=3*n:=by{intro P' s0' t' tr' hsh' hs1' hs2' h0' h1' ⟨p,aS⟩ h2a' h2b' h2c' h3';let U':=J tr';have htr_u':H U' (K,D) tr' t':=by{have bh:s0'=(K,D):=Vm hs1' hs2';have:=Ap hsh'.1;rwa[bh]at this};have l:∀j≠p,∀a,¬Ak (U' j) Q a:=λj R a=>h2a' p j a R.symm aS;have b:∀j≠p,¬Af (U' j) Q:=λj R=>h2c' p j R.symm aS;have aT:AO (U' p) Q:=by{obtain⟨q,hq⟩:=h1';by_cases bc:q=p;rwa[<-bc];exact hq.elim (λ⟨a,hp⟩=>Vx hp (l q bc a)) (λha=>Vx ha (b q bc))};obtain⟨j0,aH,bb⟩:=h3' p (Ae aS) aT;have bm:AO (U' j0) K:=bb.elim id λh => h.elim (λ⟨a,hp⟩=>Vx hp (l j0 aH a)) (λha=>Vx ha (b j0 aH));have aw:¬Af (U' p) Q:=λan=>bm.elim (λ⟨a0,af⟩=>h2b' j0 p a0 aH af an) (λaq=>h2c' j0 p aH aq an);have aI:∃a1,Ak (U' p) Q a1:=aT.elim id (λha=>Vx ha aw);have X:∀j≠p,¬Af (U' j) K:=λj R aq=>by{obtain⟨a1,aj⟩:=aI;exact h2a' j p a1 R aq aj};have aY:∃j≠p,∃a0,Ak (U' j) K a0:=bm.elim (λ⟨a,hp⟩=>⟨j0,aH,a,hp⟩) (λha=>Vx ha (X j0 aH));obtain⟨O,a0,c0,ap,bM,af,bq,a6⟩:=aK (S:=(·≠p)) aY;obtain⟨_,a1,c1,rfl,bG,aj,bo,a8⟩:=aK (S:=(p=·)) ⟨p,rfl,aI⟩;have ac:=DS af bq (λh=>a6 h O ap a0);have ad:=DS aj bo (λh=>a8 h p rfl a1);have m0:=BL htr_u' af;have m1:=BL htr_u' aj;refine BA hn hsh' hs1' hs2' (m:=.m6) (a0:=a0) (a1:=a1) ap ⟨bM,bG⟩ ⟨m0.1,m0.2.1,m0.2.2,m1.1,m1.2.1,m1.2.2,λ⟨_,_,bF,_⟩=>l O ap K (Uf ((BY O Q K).mp bF)),ac.1,ac.2,ad.1,ad.2,a2 O K (X O ap),a2 O Q (b O ap),a2 p Q aw,(Fg p K).mpr aS,aB O Q K (l O ap K),aB O Q Q (l O ap Q)⟩ (λj _ z d=>by cases d;exact X j z;exact b j z) (λaC j _ z a=>a6 (by dsimp only[Bu]at aC;exact Vp.mp (by simpa[EY]using aC)) j z a) (λ_ j _ z a aA=>l j z a (Uf aA)) ag};by_cases h4:∃p,Af (e p) K;{exact a7 v av ao h0 h1 h4 be aN bs (λp af aj=>by{push Not at h3;obtain⟨j,z,hjp'⟩:=h3 p af aj;by_cases hj:AO (e j) K;exact⟨j,z,Uf hj⟩;exact⟨j,z,Ae (hjp' hj)⟩})};by_cases h5:∃p,Af (e p) Q;({cases bO:t.1;({let tr':=(tr.reverse.map AX).map (A2 t);(have hsh':An (Az t (Aq P)) (K,D) (A1 t s0) tr':=by{have hs:=DD t (ES v);rwa[show A1 t t=(K,D)by ext j<;>simp[A1]]at hs});have hu':J tr'=Az t (Aq e):=by{rw[show tr'=(tr.map (A2 t)).reverse.map AX by simp only[tr',<-List.map_reverse,List.map_map];congr 1];exact Gi t tr};(have aa:∀j d,Af (J tr' j) d↔Af (e j) (!d):=λj d=>by{rw[hu'];cases d<;>cases h':t.2 j<;>simp[Af,Az,Aq,bO,h',and_comm]});(have ai:∀j d a,Ak (J tr' j) d a↔Ak (e j) (!d) (xor (t.2 j) a):=λj d a=>by{rw[hu'];cases d<;>cases a<;>cases h':t.2 j<;>simp[Ak,Ai,AU,A3,Az,Aq,bO,h',and_comm,or_comm,or_left_comm]});have V:∀j d,AO (J tr' j) d↔AO (e j) (!d):=λj d=>by{simp only[AO,aa];exact⟨λh=>h.imp (λ⟨a,hp⟩=>⟨xor (t.2 j) a,(ai j d a).mp hp⟩) id,λh=>h.imp (λ⟨a,hp⟩=>⟨xor (t.2 j) a,(ai j d _).mpr (by simpa[Cf]using hp)⟩) id⟩};simpa[tr']using a7 hsh' rfl rfl (h1.imp λi hi=>(V i K).mpr hi) (h0.imp λi hi=>(V i Q).mpr hi) (h5.imp λp hp=>(aa p K).mpr hp) (λO G a1 R aq aj=>aN G O (xor (t.2 G) a1) R.symm ((ai G Q a1).mp aj) ((aa O K).mp aq)) (λO G a0 R af an=>be G O (xor (t.2 O) a0) R.symm ((aa G Q).mp an) ((ai O K a0).mp af)) (λO G R aq an=>bs G O R.symm ((aa G Q).mp an) ((aa O K).mp aq)) (λp af aj=>by{push Not at h3;obtain⟨j,z,hjp'⟩:=h3 p ((V p Q).mp aj) ((V p K).mp af);by_cases hj:AO (e j) K;exact⟨j,z,Ae ((V j Q).mpr hj)⟩;exact⟨j,z,Uf ((V j K).mpr (hjp' hj))⟩})});{obtain⟨p,aS⟩:=h5;push Not at h4 h3;have f:∀j≠p,∀a,¬Ak (e j) K a:=λj R a hp=>aN j p a R hp aS;have aM:AO (e p) K:=by{obtain⟨q,hq⟩:=h0;by_cases bc:q=p;rwa[<-bc];exact hq.elim (λ⟨a,hp⟩=>Vx hp (f q bc a)) (λha=>Vx ha (h4 q))};have aG:∃a0,Ak (e p) K a0:=aM.elim id (λha=>Vx ha (h4 p));have b:∀j≠p,¬Af (e j) Q:=λj R an=>by{obtain⟨a0,af⟩:=aG;exact aN p j a0 R.symm af an};obtain⟨j1,bj,bd⟩:=h3 p aM (Ae aS);have a4:∃j≠p,∃a1,Ak (e j) Q a1:=by{have bH:AO (e j1) Q:=by{by_cases hj:AO (e j1) K;exact hj.elim (λ⟨a,hp⟩=>Vx hp (f j1 bj a)) (λha=>Vx ha (h4 j1));exact bd hj};exact bH.elim (λ⟨a,hp⟩=>⟨j1,bj,a,hp⟩) (λha=>Vx ha (b j1 bj))};obtain⟨_,a0,c0,rfl,bM,af,bq,a6⟩:=aK (S:=(p=·)) ⟨p,rfl,aG⟩;obtain⟨G,a1,c1,as,bG,aj,bo,a8⟩:=aK (S:=(·≠p)) a4;have ac:=DS af bq (λh=>a6 h p rfl a0);have ad:=DS aj bo (λh=>a8 h G as a1);have m0:=BL am af;have m1:=BL am aj;exact BA hn v av ao (m:=.m7) (a0:=a0) (a1:=a1) as.symm ⟨bM,bG,bO⟩ ⟨m0.1,m0.2.1,m0.2.2,m1.1,m1.2.1,m1.2.2,λ⟨_,_,_,bL⟩=>f G as K (Uf ((BY G K K).mp bL)),ac.1,ac.2,ad.1,ad.2,a2 G K (h4 G),a2 G Q (b G as),a2 p K (h4 p),(Fg p Q).mpr aS,aB G K K (f G as K),aB G K Q (f G as Q)⟩ (λj z _ d=>by cases d;exact h4 j;exact b j z) (λ_ j z _ a aA=>f j z a (Uf aA)) (λaC j z _ a=>a8 (by dsimp only[Bu]at aC;exact Vp.mp (by simpa[EY]using aC)) j z a) ag}});push Not at h4 h5;have ae:∀i d,¬Af (e i) d:=λi d=>by{cases d;exact h4 i;exact h5 i};have ak:∀j d,Ch (I e j) d=K:=λj d=>a2 j d (ae j d);let w (d:L):Prop:=∃i a,Ai (e i) d a;let y (d:L) (i:Fin n) (a:L):Prop:=if w d then Ai (e i) d a else Ak (e i) d a;have s:∀d i a,y d i a->Ak (e i) d a:=λd i a hm=>by{dsimp only[y]at hm;by_cases h1:w d;rw[Vu h1]at hm;exact Uf hm;rw[Vv h1]at hm;exact hm};have A:∀d i a,Ai (e i) d a->y d i a:=λd i a h=>by{dsimp only[y];rw[Vu ⟨i,a,h⟩];exact h};have ar:∀d,(if w d then 1 else 2)=2->∀j a,¬Ai (e j) d a:=λd hc j a aA=>by{rw[Vu ⟨j,a,aA⟩]at hc;omega};have ax:∀{d i a},y d i a->(let c:=if w d then 1 else 2;(c=1->C1 (I e i) d a=Q)/\(c=2->C1 (I e i) d a=K/\(HJ (I e i) d a=Q\/HK (I e i) d a=Q))):=λ{d i a} hm => DS (s d i a hm) (λhc=>by dsimp only[y]at hm;by_cases h:w d;simpa[h]using hm;simp[h]at hc) (λhc=>ar d hc i a);by_cases aD:∃p a,y K p a/\y Q p a;{obtain⟨p,a,a5,a3⟩:=aD;exact HE hn v av ao (s K p a a5) (s Q p a a3) ae (λbE i a' aA=>by dsimp only[y]at a5;rw[Vu ⟨i,a',aA⟩]at a5;exact bE a5) (λbE i a' aA=>by dsimp only[y]at a3;rw[Vu ⟨i,a',aA⟩]at a3;exact bE a3)};by_cases aV:∃O G a0 a1,O≠G/\y K O a0/\y Q G a1;({push Not at aD;obtain⟨i0',i1',a0',a1',hne',hm0',hm1'⟩:=aV;let c0:ℕ := if w K then 1 else 2;let c1:ℕ := if w Q then 1 else 2;let aO:M3C:=if w K then(if w Q then .m0 else .m1)else(if w Q then .m2 else .m3);have bK:∃O G a0 a1,O≠G/\y K O a0/\y Q G a1/\¬(a0=Q/\a1=Q/\F (I e O) 2 0=Q/\F (I e G) 0 2=Q):=by{by_cases bn:a0'=Q/\a1'=Q/\F (I e i0') 2 0=Q/\F (I e i1') 0 2=Q;exact⟨i1',i0',K,K,hne'.symm,A K i1' K ((BY i1' K K).mp bn.2.2.2),A Q i0' K ((BY i0' Q K).mp bn.2.2.1),λh=>Uk h.1⟩;exact⟨i0',i1',a0',a1',hne',hm0',hm1',bn⟩};obtain⟨O,G,a0,a1,R,a5,a3,bA⟩:=bK;have ac:=ax a5;have ad:=ax a3;have a9:∀d j a,(if(if w d then 1 else 2)=1 then C1 (I e j) d a else Cg (I e j) d a)=Q->y d j a:=λd j a h=>by{dsimp only[y];by_cases hd:w d;simp only[hd,↓reduceIte]at h ⊢;exact(BY j d a).mp h;simp only[hd,↓reduceIte,OfNat.ofNat_ne_one]at h ⊢;exact(JX j d a).mp h};have aF:∀j a,¬((if c0=1 then C1 (I e j) K a else Cg (I e j) K a)=Q /\ (if c1=1 then C1 (I e j) Q a else Cg (I e j) Q a)=Q):=λj a ⟨hA,hB⟩ => aD j a (a9 K j a hA) (a9 Q j a hB);have au:=(⟨ak O K,ak O Q,ak G K,ak G Q,λhc=>(⟨U O K (!a0) (ar K hc O (!a0)),U G K K (ar K hc G K),U G K Q (ar K hc G Q)⟩:_/\_/\_),λhc=>(⟨U G Q (!a1) (ar Q hc G (!a1)),U O Q K (ar Q hc O K),U O Q Q (ar Q hc O Q)⟩:_/\_/\_),aF O,aF G⟩:_/\_/\_/\_/\_/\_/\_/\_);have m0:=BL am (s K O a0 a5);have m1:=BL am (s Q G a1 a3);exact BA hn v av ao (m:=aO) (a0:=a0) (a1:=a1) R (by dsimp only[aO,c0,c1];split_ifs<;>simp[CS]) ⟨m0.1,m0.2.1,m0.2.2,m1.1,m1.2.1,m1.2.2,bA,ac.1,ac.2,ad.1,ad.2,by dsimp only[aO];by_cases h1:w K<;>by_cases h2:w Q<;>simp only[h1,h2,c0,c1,↓reduceIte]at au ⊢<;>exact au⟩ (λj _ _ d=>ae j d) (λaC j _ _ a=>ar K (by dsimp only[Bu,aO,c0]at aC ⊢;by_cases h1:w K<;>by_cases h2:w Q<;>simp[h1,h2]at aC ⊢) j a) (λaC j _ _ a=>ar Q (by dsimp only[Bu,aO,c1]at aC ⊢;by_cases h1:w K<;>by_cases h2:w Q<;>simp[h1,h2]at aC ⊢) j a) ag});push Not at aD aV h3;have aP:∀d,(∃i,AO (e i) d)->∃p a,y d p a:=λd hd=>by{by_cases h1:w d;obtain⟨p,a,aA⟩:=h1;exact⟨p,a,A d p a aA⟩;obtain⟨p,⟨a,hp⟩|ha⟩:=hd;exact⟨p,a,by dsimp only[y];rw[Vv h1];exact hp⟩;exact Vx ha (ae p d)};obtain⟨p,a0,Y⟩:=aP K h0;obtain⟨p1,bi,ab⟩:=aP Q h1;have bN:p=p1:=by{by_contra R;exact aV p p1 a0 bi R Y ab};subst bN;(have bt:bi=!a0:=by{cases a0<;>cases bi<;>first|rfl|exact Vx ab (aD p _ Y)});subst bt;have r:∀j≠p,∀a,¬Ai (e j) K a:=λj R a h=>aV j p a (!a0) R (A K j a h) ab;have o:∀j≠p,∀a,¬Ai (e j) Q a:=λj R a h=>aV p j a0 a R.symm Y (A Q j a h);obtain⟨aQ,bg,bl⟩:=h3 p (Uf ⟨a0,s K p a0 Y⟩) (Uf ⟨!a0,s Q p (!a0) ab⟩);by_cases aR:∃j≠p,∃a1,Ak (e j) Q a1;({obtain⟨j,z,a1,aZ⟩:=aR;have bU:w Q:=by{by_contra hnf;exact aV p j a0 a1 z.symm Y (by dsimp only[y];rw[Vv hnf];exact aZ)};have bz:Ai (e p) Q (!a0):=by{dsimp only[y]at ab;rwa[Vu bU]at ab};let c0:ℕ := if w K then 1 else 2;have ac:=ax Y;have ad:=DS (c:=2) aZ (by omega) (λ_=>o j z a1);have m0:=BL am (s K p a0 Y);have m1:=BL am aZ;have bk:=λa=>U j K a (r j z a);have bp:=λa=>U j Q a (o j z a);exact BA hn v av ao (m:=.m4) (c0:=c0) (c1:=2) (a0:=a0) (a1:=a1) z.symm ⟨by dsimp only[c0];split_ifs<;>simp,rfl⟩ ⟨m0.1,m0.2.1,m0.2.2,m1.1,m1.2.1,m1.2.2,λ⟨_,_,_,bL⟩=>r j z K ((BY j K K).mp bL),ac.1,ac.2,ad.1,ad.2,ak p K,ak p Q,ak j K,ak j Q,(BY p Q (!a0)).mpr bz,U p K (!a0) (λh=>aD p (!a0) (A K p (!a0) h) ab),U p Q a0 (λh=>aD p a0 Y (A Q p a0 h)),bk K,bk Q,bp K,bp Q⟩ (λk _ _ d=>ae k d) (λ_ k aW _ a=>r k aW a) (λ_ k aW _ a=>o k aW a) ag});{push Not at aR;have ba:∃j≠p,∃aL,Ak (e j) K aL:=by{have b4:AO (e aQ) K:=by{by_contra hnf;exact(bl hnf).elim (λ⟨a,hp⟩=>aR aQ bg a hp) (ae aQ Q)};exact b4.elim (λ⟨a,hp⟩=>⟨aQ,bg,a,hp⟩) (λha=>Vx ha (ae aQ K))};obtain⟨j,z,aL,aX⟩:=ba;have bV:w K:=by{by_contra hnf;exact aV j p aL (!a0) z (by dsimp only[y];rw[Vv hnf];exact aX) ab};have bw:Ai (e p) K a0:=by{dsimp only[y]at Y;rwa[Vu bV]at Y};let a1_p':=!a0;have az:(!a1_p')=a0:=UY a0;let c1:ℕ := if w Q then 1 else 2;have ad:=ax ab;have ac:=DS (c:=2) aX (by omega) (λ_=>r j z aL);have m0:=BL am aX;have m1:=BL am (s Q p a1_p' ab);have bk:=λa=>U j K a (r j z a);have bp:=λa=>U j Q a (o j z a);exact BA hn v av ao (m:=.m5) (c0:=2) (c1:=c1) (a0:=aL) (a1:=a1_p') z ⟨rfl,by dsimp only[c1];split_ifs<;>simp⟩ ⟨m0.1,m0.2.1,m0.2.2,m1.1,m1.2.1,m1.2.2,λ⟨_,_,bF,_⟩=>o j z K ((BY j Q K).mp bF),ac.1,ac.2,ad.1,ad.2,ak j K,ak j Q,ak p K,ak p Q,(BY p K (!a1_p')).mpr (az.symm▸bw),U p K a1_p' (λh=>aD p a1_p' (A K p a1_p' h) ab),U p Q (!a1_p') (λh=>aD p a0 Y (A Q p a0 (az▸h))),bk K,bk Q,bp K,bp Q,λhc=>⟨aB j Q K (aR j z K),aB j Q Q (aR j z Q),aB p Q (!a1_p') (λh=>aD p a0 Y (by dsimp only[y];rw[Vv (λb6=>by dsimp only[c1]at hc;rw[Vu b6]at hc;omega)];exact az▸h))⟩⟩ (λk _ _ d=>ae k d) (λ_ k _ aW a=>r k aW a) (λ_ k _ aW a=>o k aW a) ag}}
end Case2
lemma I3{n:ℕ}(w:5<=n){k:ℕ}(G:k∈AttainableLengths n)(y:∀g<4096,Bx g=Q)(x:∀g<4096,BE g=Q)(s:∀g<4096,Bw g=Q)(f:∀m c0 c1 ts a0 a1 tl0 tl1,CS m c0 c1 ts->CH m c0 c1 ts a0 a1 tl0 tl1=Q):k<=3*n:=by{classical obtain⟨A,q,t,e⟩:=G;obtain⟨v,o,z⟩:=Db.mp e.1;have h:An A q t v:=⟨z,λtr' htr'=>by{rw[o];exact e.2 (Db.mpr ⟨tr',rfl,htr'⟩)}⟩;have a:=DD q h;(have r:A1 q q=(K,D):=by{ext j<;>simp[A1]});rw[r]at a;have l:(v.map (A2 q)).length<=3*n:=by{by_cases b:∀i:Fin n,¬AO (J (v.map (A2 q)) i) Q;exact FE w a rfl b;{by_cases c:∀i:Fin n,¬AO (J (v.map (A2 q)) i) K;exact H3 w a rfl c;{push Not at b c;exact I2 w a rfl rfl c b y x s f}}};rw[<-o];simpa using l}
lemma GB{f:Nat->L}
 (c:AS f 9 0=Q) (b:AS f 9 1=Q)
 (k:AS f 9 2=Q) (j:AS f 9 3=Q)
 (i:AS f 9 4=Q) (a:AS f 9 5=Q)
 (h:AS f 9 6=Q) (e:AS f 9 7=Q) :
 ∀g<4096,f g=Q:=λg l=>by
 match hq:g / 512 with
 | 0=>exact BC c (by omega) (by omega)
 | 1=>exact BC b (by omega) (by omega)
 | 2=>exact BC k (by omega) (by omega)
 | 3=>exact BC j (by omega) (by omega)
 | 4=>exact BC i (by omega) (by omega)
 | 5=>exact BC a (by omega) (by omega)
 | 6=>exact BC h (by omega) (by omega)
 | 7=>exact BC e (by omega) (by omega)
 | _+8=>omega
lemma L4:AS Bx 9 0=Q:=rfl
lemma L5:AS Bx 9 1=Q:=rfl
lemma L6:AS Bx 9 2=Q:=rfl
lemma L7:AS Bx 9 3=Q:=rfl
lemma L8:AS Bx 9 4=Q:=rfl
lemma L9:AS Bx 9 5=Q:=rfl
lemma Ma:AS Bx 9 6=Q:=rfl
lemma Mb:AS Bx 9 7=Q:=rfl
lemma Mc:AS BE 9 0=Q:=rfl
lemma Md:AS BE 9 1=Q:=rfl
lemma Me:AS BE 9 2=Q:=rfl
lemma Mf:AS BE 9 3=Q:=rfl
lemma Mg:AS BE 9 4=Q:=rfl
lemma Mh:AS BE 9 5=Q:=rfl
lemma Mi:AS BE 9 6=Q:=rfl
lemma Mj:AS BE 9 7=Q:=rfl
lemma Mk:AS Bw 9 0=Q:=rfl
lemma Ml:AS Bw 9 1=Q:=rfl
lemma Mm:AS Bw 9 2=Q:=rfl
lemma Mn:AS Bw 9 3=Q:=rfl
lemma Mo:AS Bw 9 4=Q:=rfl
lemma Mp:AS Bw 9 5=Q:=rfl
lemma Mq:AS Bw 9 6=Q:=rfl
lemma Mr:AS Bw 9 7=Q:=rfl
def run2(m:M3C)(e c:Nat)(g f b a:L):L:=CH m e c g f b a K&&CH m e c g f b a Q
def GH(m:M3C)(c b:Nat)(f e a:L):L:=run2 m c b f e a K&&run2 m c b f e a Q
def Iz(m:M3C)(b a:Nat)(e c:L):L:=GH m b a e c K&&GH m b a e c Q
def DT(m:M3C)(c b:Nat)(a:L):L:=Iz m c b a K&&Iz m c b a Q
def Hg(m:M3C)(b a:Nat):L:=DT m b a K&&DT m b a Q
lemma GC{m c0 c1 ts a0 a1 tl0}(h:run2 m c0 c1 ts a0 a1 tl0=Q)(a:L):CH m c0 c1 ts a0 a1 tl0 a=Q:=by{dsimp only[run2]at h;rw[Uw]at h;cases a;exact h.1;exact h.2}
lemma CM{m c0 c1 ts a0 a1}(h:GH m c0 c1 ts a0 a1=Q)(b a:L):CH m c0 c1 ts a0 a1 b a=Q:=by{dsimp only[GH]at h;rw[Uw]at h;cases b;exact GC h.1 a;exact GC h.2 a}
lemma DU{m c0 c1 ts a0}(h:Iz m c0 c1 ts a0=Q)(c b a:L):CH m c0 c1 ts a0 c b a=Q:=by{dsimp only[Iz]at h;rw[Uw]at h;cases c;exact CM h.1 b a;exact CM h.2 b a}
lemma BS{m c0 c1 ts}(h:DT m c0 c1 ts=Q)(e c b a:L):CH m c0 c1 ts e c b a=Q:=by{dsimp only[DT]at h;rw[Uw]at h;cases e;exact DU h.1 c b a;exact DU h.2 c b a}
lemma D3{m c0 c1}(h:Hg m c0 c1=Q)(f e c b a:L):CH m c0 c1 f e c b a=Q:=by{dsimp only[Hg]at h;rw[Uw]at h;cases f;exact BS h.1 e c b a;exact BS h.2 e c b a}
lemma Lu:Iz .m0 1 1 K K=Q:=rfl
lemma K9:GH .m0 1 1 K Q K=Q:=rfl
lemma J6:CH .m0 1 1 K Q Q K K=Q:=rfl
lemma J7:CH .m0 1 1 K Q Q K Q=Q:=rfl
lemma KP:run2 .m0 1 1 K Q Q Q=Q:=rfl
lemma Lv:Iz .m0 1 1 Q K=Q:=rfl
lemma La:GH .m0 1 1 Q Q K=Q:=rfl
lemma J8:CH .m0 1 1 Q Q Q K K=Q:=rfl
lemma J9:CH .m0 1 1 Q Q Q K Q=Q:=rfl
lemma KQ:run2 .m0 1 1 Q Q Q Q=Q:=rfl
lemma Lw:Iz .m1 1 2 K K=Q:=rfl
lemma Lb:GH .m1 1 2 K Q K=Q:=rfl
lemma Lc:GH .m1 1 2 K Q Q=Q:=rfl
lemma Lx:Iz .m1 1 2 Q K=Q:=rfl
lemma Ld:GH .m1 1 2 Q Q K=Q:=rfl
lemma Le:GH .m1 1 2 Q Q Q=Q:=rfl
lemma Ly:Iz .m2 2 1 K K=Q:=rfl
lemma Lf:GH .m2 2 1 K Q K=Q:=rfl
lemma Lg:GH .m2 2 1 K Q Q=Q:=rfl
lemma Ms:DT .m2 2 1 Q=Q:=rfl
lemma Mt:DT .m3 2 2 K=Q:=rfl
lemma Mu:DT .m3 2 2 Q=Q:=rfl
lemma Mv:DT .m4 1 2 K=Q:=rfl
lemma Mw:DT .m4 1 2 Q=Q:=rfl
lemma Lz:Hg .m4 2 2=Q:=rfl
lemma Mx:DT .m5 2 1 K=Q:=rfl
lemma My:DT .m5 2 1 Q=Q:=rfl
lemma LA:Hg .m5 2 2=Q:=rfl
lemma LB:Hg .m6 1 1=Q:=rfl
lemma LC:Hg .m6 1 2=Q:=rfl
lemma LD:Hg .m6 2 1=Q:=rfl
lemma LF:Hg .m6 2 2=Q:=rfl
lemma LG:DT .m7 1 1 Q=Q:=rfl
lemma LH:DT .m7 1 2 Q=Q:=rfl
lemma LI:DT .m7 2 1 Q=Q:=rfl
lemma LJ:DT .m7 2 2 Q=Q:=rfl
lemma Jj{m:M3C}{i h:ℕ}{f e c b a:L}(g:CS m i h f):CH m i h f e c b a=Q:=by{cases m;({obtain⟨rfl,rfl⟩:=g;(cases f<;>cases e);exact DU Lu c b a;{cases c;exact CM K9 b a;{cases b;{cases a;exact J6;exact J7};{exact GC KP a}}};exact DU Lv c b a;{cases c;exact CM La b a;{cases b;{cases a;exact J8;exact J9};{exact GC KQ a}}}});({obtain⟨rfl,rfl⟩:=g;(cases f<;>cases e);exact DU Lw c b a;{cases c;exact CM Lb b a;exact CM Lc b a};exact DU Lx c b a;{cases c;exact CM Ld b a;exact CM Le b a}});{obtain⟨rfl,rfl⟩:=g;cases f;{cases e;exact DU Ly c b a;{cases c;exact CM Lf b a;exact CM Lg b a}};exact BS Ms e c b a};{obtain⟨rfl,rfl⟩:=g;cases f;exact BS Mt e c b a;exact BS Mu e c b a};{obtain⟨rfl|rfl,rfl⟩:=g;{cases f;exact BS Mv e c b a;exact BS Mw e c b a};{exact D3 Lz f e c b a}};{obtain⟨rfl,rfl|rfl⟩:=g;{cases f;exact BS Mx e c b a;exact BS My e c b a};{exact D3 LA f e c b a}};{obtain⟨rfl|rfl,rfl|rfl⟩:=g;exact D3 LB f e c b a;exact D3 LC f e c b a;exact D3 LD f e c b a;exact D3 LF f e c b a};{obtain⟨rfl|rfl,rfl|rfl,rfl⟩:=g;exact BS LG e c b a;exact BS LH e c b a;exact BS LI e c b a;exact BS LJ e c b a}}
lemma upper_bound{n:ℕ}(b:5<=n){k:ℕ}(a:k∈AttainableLengths n):k<=3*n:=I3 b a (GB L4 L5 L6 L7 L8 L9 Ma Mb) (GB Mc Md Me Mf Mg Mh Mi Mj) (GB Mk Ml Mm Mn Mo Mp Mq Mr) (λ_ _ _ _ _ _ _ _ h=>Jj h)
end N
theorem OMA.solution : type_of% @OMA.S_oeis_a290642.main := fun n a => ⟨N.lower_bound (by omega), fun k b => N.upper_bound a b⟩

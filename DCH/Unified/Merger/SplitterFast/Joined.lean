module
public import DCH.Unified.Merger.SplitterFast.Join
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SplitterFast
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep C_split)
open scoped Classical

open Splitter.Full (Side pivot protect overlay protect_runs Flipped flipHeap flip_runs flipStep preserve
  insertFee weighted scaled Output cutPorts cutEnd shape)


theorem residual {l m x y z : ℕ} (eq : l+m = x+y) (le : m ≤ y) :
    sizeCredit l + sizeCredit z + C_open*m ≤ sizeCredit x + sizeCredit z + C_open*y := by
  have a := sizeCredit_many x (y-m)
  rw [show x+(y-m) = l by omega] at a
  have b := congrArg (C_open * ·) (Nat.sub_add_cancel le)
  rw [Nat.mul_add] at b
  omega

theorem ends_fee {i x y z n : ℕ} (eq : x+y+z = n) (pos : i = x ∨ i = x+1) (lo : 0 < i) :
    sizeCredit (min i n) + sizeCredit (n-(i-1)) ≤
      sizeCredit x + sizeCredit z + C_open*y + C_open := by
  have a := sizeCredit_many z y
  have b := sizeCredit_extend x
  have d := sizeCredit_extend (z+y)
  rcases pos with e|e <;> subst i
  · rw [min_eq_left (by omega),show n-(x-1) = z+y+1 by omega];omega
  by_cases e : x+1 ≤ n
  · rw [min_eq_left e,show n-(x+1-1) = z+y by omega];omega
  rw [min_eq_right (by omega),show n-(x+1-1) = z+y by omega,show n=x by omega];omega

def joinedEnd := branch 21 27 (liftCode saveJoined) finishCode
def queryJoined (o : Program) := seq (liftCode (resetCursors.toRoutine 27)) (seq (advanceCode o) joinedEnd)
def joinedFee := finishFee+C_open+250

variable {s : Mem} {xs ys zs : List Item} {p q cost phi : ℕ} {a g b f h : Rows}
  {es : Entries} {old c : ProtectedColoring es.length} {oracle : Program}

theorem joined_end {orig : List Item} {origEq : values orig = es} (u : Blocks s xs ys zs p q a g b f) (eq : values (xs ++ ys ++ zs) = es)
    (ord : (es.map Prod.fst).Pairwise (· < ·))
    (stop : Stopped s orig xs ys zs (reindex c (size_eq origEq))) :
    ∃ t z w, Run joinedEnd s t w (f.keys.card+2*es.length+9) ∧ Answer (Wrapped true JoinedRep) es c t f z ∧
      w+z ≤ joinedPhi p q xs.length ys.length zs.length+(finishFee+C_open+1) := by
  have sz := u.size
  have len : length3 xs ys zs = es.length := by simpa [length3,Nat.add_assoc] using size_eq eq
  rcases stop.2 with ⟨nil,valid,cov⟩|⟨i,hit,pos,pt,rank⟩
  · have cv : SplitterJoin.Valid c xs.length (xs.length+ys.length) := by
      refine ⟨⟨valid.bracket.ordered,?_,valid.bracket.lower,valid.bracket.upper⟩⟩
      rw [←len,length3];omega
    obtain ⟨t,d,go,heap,dis,flag,rep⟩ := saveJoined_runs u eq ord cv
    exact ⟨t,joinedPhi p q xs.length ys.length zs.length,_,(Run.yes (nil.trans u.left.null.symm) (lifted go)).mono le_rfl (by omega),
      .inl ⟨flag,cov,d,heap,dis,rep⟩,by unfold finishFee;omega⟩
  · have real := (show c.Uncolored i from hit).real
    obtain ⟨t,m,z,w,go,out,idx,ne,fee⟩ := finish_runs u pt rank pos real.1 real.2 eq ord
    have e := ends_fee (y:=ys.length) (z:=zs.length) (n:=es.length) len pos real.1
    refine ⟨t,_,_,(Run.no ne go).mono le_rfl (by omega),.inr ⟨i,m,hit,idx,z,out,rfl⟩,?_⟩
    rw [List.length_take,List.length_drop,joinedPhi];omega

theorem joined_query {u : Mem} {v₀ : Regs} (k₀ : Restored u s v₀ true)
    (r : JoinedRep v₀ es old phi h) (heap : s.heap = h ∪ f)
    (dis : h.Disjoint f) (hm : old.Shrinks c)
    (o : EntryOracle oracle cost f (s.reg 4) (s.reg 5) es c) :
    ∃ t z w, Run (queryJoined oracle) s t w (f.keys.card+2*es.length+9) ∧
      Answer (Wrapped true JoinedRep) es c t f z ∧ w+(1+cost)*z ≤ (1+cost)*(phi+joinedFee) := by
  have cap := r.space
  obtain ⟨v,xs,ys,zs,p,q,a,g,b,start,u,red,blue,eq,ord,valid,val,_⟩ := reset_runs k₀ r heap dis
  have co : EntryOracle oracle cost f (v.reg 4) (v.reg 5) es c := by rw [red,blue];exact o
  have ok := valid.shrinks hm
  have len := size_eq eq
  have vc : SplitterJoin.Valid (reindex c len) xs.length (xs.length+ys.length) :=
    ⟨⟨ok.bracket.ordered,by rw [len];exact ok.bracket.bounded,ok.bracket.lower,ok.bracket.upper⟩⟩
  have sorted : ((xs ++ ys).map Item.key).Pairwise (· < ·) := by
    have all : ((xs ++ ys ++ zs).map Item.key).Pairwise (· < ·) := by
      rw [←eq] at ord
      simpa [values,Function.comp_def] using ord
    rw [List.map_append,List.pairwise_append] at all
    exact all.1
  obtain ⟨y,j,ls,ms,p',l,d,k,first,_,more,uj,vals,stop,le,paid⟩ :=
    advance_parts u (co.items eq) rfl vc sorted
  obtain ⟨t,z,w,last,out,fee⟩ := joined_end (origEq:=eq) uj (vals.trans eq) ord stop
  have size : s.size ≤ f.keys.card+2*es.length+9 := by
    rw [Store.size,heap,rows_union_card dis];omega
  have vs := start.output_size
  have total : length3 xs ys zs = es.length := by simpa [length3,Nat.add_assoc] using len
  have charge := weighted (c:=cost) fee
  refine ⟨t,z,_,((lifted start).seq ((first.seq more).seq last)).mono le_rfl (by omega),out,?_⟩
  have len' := size_eq vals
  simp only [values,List.length_map,List.length_append] at len'
  have extra := Nat.mul_le_mul_left (1+cost) (residual (l:=ls.length) (z:=zs.length) (x:=xs.length) (by omega) le)
  rw [val,joinedFee,joinedPhi]
  unfold joinedPhi at charge
  simp only [Nat.mul_add] at paid charge extra ⊢
  omega

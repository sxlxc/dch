module
public import DCH.Unified.Merger.Splitter.JoinedState
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter.Full
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut ClosedTree
open CertRefine hiding Program
open FingerTree24SplitJoin (Rep C_pot_join C_split)
open scoped Classical

def Answer (closed : SplitterIO.ClosedRep) (es : Entries) (c : ProtectedColoring es.length)
    (t : Mem) (f : Rows) (z : ℕ) :=
  (t.reg 29 = .nil ∧ (∀ i, ¬ c.Uncolored i) ∧
    ∃ h, t.heap = h ∪ f ∧ h.Disjoint f ∧ closed (t.reg 0) es c z h) ∨
  (∃ i, ∃ m : Item, c.Uncolored i ∧ es[i-1]? = some (m.key,m.payload) ∧
    Output t (es.take i) (es.drop (i-1)) m f z)

def joinedEnd := branch 21 27 (liftCode pack) finishCode
def queryJoined (o : Program) := seq (liftCode unpack) (seq (advanceCode o) joinedEnd)
def joinedFee := finishFee+250

variable {s : Mem} {xs ys zs : List Item} {p q cost phi : ℕ} {a g b f h : Rows}
  {es : Entries} {old c : ProtectedColoring es.length} {oracle : Program}

theorem joined_end {orig : List Item} {origEq : values orig = es} (u : Blocks s xs ys zs p q a g b f) (eq : values (xs ++ ys ++ zs) = es)
    (ord : (es.map Prod.fst).Pairwise (· < ·))
    (stop : Stopped s orig xs ys zs (reindex c (size_eq origEq))) :
    ∃ t z w, Run joinedEnd s t w (f.keys.card+2*es.length+9) ∧ Answer JoinedRep es c t f z ∧
      w+z ≤ savedBlocks p q ys.length+(finishFee+1) := by
  have sz := u.size
  have len : length3 xs ys zs = es.length := by simpa [length3,Nat.add_assoc] using size_eq eq
  rcases stop.2 with ⟨nil,valid,cov⟩|⟨i,hit,pos,pt,rank⟩
  · have cv : SplitterJoin.Valid c xs.length (xs.length+ys.length) := by
      refine ⟨⟨valid.bracket.ordered,?_,valid.bracket.lower,valid.bracket.upper⟩⟩
      rw [←len,length3];omega
    obtain ⟨t,d,go,heap,dis,flag,rep⟩ := pack_runs u eq ord cv
    exact ⟨t,savedBlocks p q ys.length,_,(Run.yes (nil.trans u.left.null.symm) (lifted go)).mono le_rfl (by omega),
      .inl ⟨flag,cov,d,heap,dis,rep⟩,by unfold finishFee;omega⟩
  · have real := (show c.Uncolored i from hit).real
    obtain ⟨t,m,z,w,go,out,idx,ne,fee⟩ := finish_runs u pt rank pos real.1 real.2 eq ord
    exact ⟨t,z,_,(Run.no ne go).mono le_rfl (by omega),.inr ⟨i,m,hit,idx,out⟩,by omega⟩

theorem joined_query (r : JoinedRep (s.reg 0) es old phi h) (heap : s.heap = h ∪ f)
    (dis : h.Disjoint f) (hm : old.Shrinks c)
    (o : EntryOracle oracle cost f (s.reg 4) (s.reg 5) es c) :
    ∃ t z w, Run (queryJoined oracle) s t w (f.keys.card+2*es.length+9) ∧
      Answer JoinedRep es c t f z ∧ w+(1+cost)*z ≤ (1+cost)*(phi+joinedFee) := by
  have cap := r.space
  obtain ⟨v,xs,ys,zs,p,q,a,g,b,start,u,red,blue,eq,ord,valid,val,_⟩ := unpack_runs r heap dis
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
  obtain ⟨y,j,ls,ms,p',l,d,k,first,_,more,uj,vals,stop,paid⟩ :=
    advance_parts u (co.items eq) rfl vc sorted
  obtain ⟨t,z,w,last,out,fee⟩ := joined_end (origEq:=eq) uj (vals.trans eq) ord stop
  have size : s.size ≤ f.keys.card+2*es.length+9 := by
    rw [Store.size,heap,rows_union_card dis];omega
  have vs := start.output_size
  have total : length3 xs ys zs = es.length := by simpa [length3,Nat.add_assoc] using len
  have charge := weighted (c:=cost) fee
  refine ⟨t,z,_,((lifted start).seq ((first.seq more).seq last)).mono le_rfl (by omega),out,?_⟩
  rw [val,joinedFee]
  simp only [Nat.mul_add] at paid charge ⊢
  omega

end DCH.Unified.Merger.Splitter.Full

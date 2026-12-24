module
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Meter
import Mathlib.Tactic

/-! A candidate must survive both of its endpoint shortcuts. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical

namespace Fixed.Meter
open TieBookWrapper (Row)
open SymbolicApply (TaggedPointRow)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (optPtr ifEq ifEq_true ifEq_false)
variable {s t u : Splitter.Mem} {line : Line} {a b : Loc} {data : Data} {sd : Bool}
  {x y : Bool} {k : Cut} {vs : List Loc}

def loadCut (i : Fin 32) : Splitter.Micro := .seqList [.read i 0 0,.read i 1 1]

def compareCut (i : Fin 32) := Routine.seq 31 (prep.toRoutine 31)
  (.seq 31 ((loadCut i).toRoutine 31) (checkCode (Exact.signCode false true)))

def compareFee := 8 + (4 + (Exact.signCode false true).cost)

theorem compareCut_runs {i : Fin 32} (h : Args s line a b) (hi : 16 ≤ i.val)
    (ptr : s.reg i = .ptr k.addr) (pin : PinnedLane data s.heap sd)
    (mk : k ∈ data.cuts sd) :
    ∃ t, (compareCut i).Runs s t compareFee s.size ∧ Kept s t ∧
      t.reg 14 = Shadow.bit (clear (trial line a b) (some k)) := by
  obtain ⟨⟨l,r⟩,_,_,_,_,_,rd,la,rb,_⟩ := pin.pins _ k mk
  obtain ⟨pre,keep,_⟩ := pack h
  let u := ((packed s line a b).put 0 (.ptr k.left.cache)).put 1 (.ptr k.right.cache)
  have go : ((loadCut i).toRoutine 31).Runs (packed s line a b) u 3 s.size := by
    apply (Step.sound _ _ _).1
    simp +decide (disch:=omega) [loadCut,Step.seqList,Step.exec,Store.put,u,keep.2 _ hi,ptr,
      keep.1,rd,la,rb,Function.update_of_ne]
  have args : Shadow.Loaded ![0,1,2,3,4,5] (base16 u)
      ![k.left.point,k.right.point,line.a.point,line.b.point,a.point,b.point] := by
    obtain ⟨_,ra,fa⟩ := h.left
    obtain ⟨_,rb,fb⟩ := h.right
    obtain ⟨_,rc,fc⟩ := h.first
    obtain ⟨_,rd,fd⟩ := h.last
    intro j;fin_cases j
    · exact ⟨_,_,rfl,l,rfl,rfl,rfl⟩
    · exact ⟨_,_,rfl,r,rfl,rfl,rfl⟩
    · exact ⟨_,_,rfl,ra,fa⟩
    · exact ⟨_,_,rfl,rb,fb⟩
    · exact ⟨_,_,rfl,rc,fc⟩
    exact ⟨_,_,rfl,rd,fd⟩
  obtain ⟨t,call,heap,flag,kept⟩ := check_runs (s:=u) (Shadow.check_exec polySideOfMeet args true)
  have k' : Kept s u := by
    refine ⟨rfl,?_⟩
    intro j hj
    simp (disch:=omega) [u,packed,Store.put,Function.update_of_ne]
  exact ⟨_,(Routine.seq_runs 31 pre (Routine.seq_runs 31 go call)).mono le_rfl
    (max_le le_rfl (max_le le_rfl le_rfl)),k'.trans ⟨heap,kept⟩,flag⟩

def filterAt (i : Fin 32) := ifEq 14 19 (.skip _ _) (ifEq i 19 (.skip _ _) (compareCut i))
def filterFee := compareFee + 1 + 1

theorem filterAt_runs {i : Fin 32} {w : Loc} (h : Args s line a b) (hi : 16 ≤ i.val)
    (ptr : s.reg i = optPtr w.shortcut) (pin : PinnedLane data s.heap sd)
    (mem : w ∈ data.lane sd) (bit : s.reg 14 = Shadow.bit x) :
    ∃ t, (filterAt i).Runs s t filterFee s.size ∧ Kept s t ∧
      t.reg 14 = Shadow.bit (x && clear (trial line a b) (owner data sd w)) := by
  cases x
  · have eq : s.reg 14 = s.reg 19 := bit.trans h.zero.symm
    exact ⟨s,(ifEq_true eq (Routine.skip_runs s)).mono
      (Nat.succ_le_succ (Nat.zero_le _)) (max_le le_rfl le_rfl),⟨rfl,fun _ _ => rfl⟩,bit⟩
  have ne : s.reg 14 ≠ s.reg 19 := by rw [bit,h.zero];simp [Shadow.bit]
  rw [← owner_addr pin mem] at ptr
  cases e : owner data sd w with
  | none =>
    rw [e] at ptr
    have eq : s.reg i = s.reg 19 := ptr.trans h.zero.symm
    exact ⟨s,(ifEq_false ne (ifEq_true eq (Routine.skip_runs s))).mono
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))
      (max_le le_rfl (max_le le_rfl le_rfl)),⟨rfl,fun _ _ => rfl⟩,bit⟩
  | some k =>
    rw [e] at ptr
    change s.reg i = .ptr k.addr at ptr
    have neq : s.reg i ≠ s.reg 19 := by rw [ptr,h.zero];simp
    obtain ⟨t,call,keep,flag⟩ := compareCut_runs h hi ptr pin (owner_mem e).1
    exact ⟨t,(ifEq_false ne (ifEq_false neq call)).mono le_rfl
      (max_le le_rfl (max_le le_rfl le_rfl)),keep,by simpa only [Bool.true_and]⟩

def measure (east : Bool) := Routine.seq 31 (initial east)
  (.seq 31 (filterAt 27) (filterAt 28))
def measureFee (east : Bool) := fee east + 1 + (filterFee + 1 + filterFee)

theorem measure_runs (east : Bool) (h : Args s line a b) (pin : PinnedLane data s.heap sd)
    (ma : a ∈ data.lane sd) (mb : b ∈ data.lane sd) :
    ∃ t, (measure east).Runs s t (measureFee east) s.size ∧ Kept s t ∧
      t.reg 14 = Shadow.bit (Safe data sd line east a b) := by
  obtain ⟨t,first,kt,bit⟩ := initial_runs east h
  have ht := h.keep kt
  have pt : PinnedLane data t.heap sd := kt.1.symm ▸ pin
  obtain ⟨u,second,ku,flag⟩ := filterAt_runs ht (by decide) ht.bypassL pt ma bit
  have hu := ht.keep ku
  have pu : PinnedLane data u.heap sd := ku.1.symm ▸ pt
  obtain ⟨v,third,kv,result⟩ := filterAt_runs hu (by decide) hu.bypassR pu mb flag
  exact ⟨v,(Routine.seq_runs 31 first (Routine.seq_runs 31 second third)).mono le_rfl
    (by simp [Store.size,ku.1,kt.1]),(kt.trans ku).trans kv,result⟩
end Fixed.Meter
end DCH.Unified.Merger.PhysMergerFinal.Start

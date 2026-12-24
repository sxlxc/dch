module
public import DCH.Unified.Merger.DisjointCore.IndexedLane
public import DCH.Unified.Merger.DisjointCore.Budget
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

namespace InitLane
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Mem Micro Code Split bit)
open FingerTree24Mut (Step)
open PerturbCmp
open CertRefine.PerturbBridge (guardPt wrap)
variable {d : Directory} {b : Bool} {a f h : Heap} {vs : List Loc} {s : Mem}

open SymbolicCreate (HeapSub)
open TieBookWrapper (volume)

theorem Indexed.keep {I : Inputs} {l n : Word} (data : Indexed d I b f h l n) : HeapSub f h := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,part,sep,_⟩ := data.parts
  intro i r lk
  rw [part.eq]
  exact rightRead part.sep (rightRead sep lk)

theorem packet_keep {ps : List Point} {ids : List ℕ} {w : Word}
    (sub : HeapSub f h) (pkt : Packet10 d f w ps ids) : Packet10 d h w ps ids := by
  induction ps generalizing w ids with
  | nil => cases ids <;> exact pkt
  | cons p ps ih =>
    cases ids with
    | nil => contradiction
    | cons i ids =>
      obtain ⟨a,r,l,e,rest⟩ := pkt
      exact ⟨a,r,sub _ _ l,e,ih rest⟩

theorem dir_keep {S : Finset Point} (sub : HeapSub f h) (dir : DirStored10 d f S) :
    DirStored10 d h S := by
  refine ⟨?_,dir.2⟩
  intro p m
  obtain ⟨r,e,q⟩ := dir.1 p m
  exact ⟨r,sub _ _ e,q⟩

abbrev Wide := Store 35 10
def switchSide : Step 35 10 := .seqList [.copy 0 17,.copy 10 18,.copy 16 0]
def both : Routine 35 10 := .seq 8 (rCopy 1 16) (.seq 8 ((indexed false).bank 19)
    (.seq 8 (switchSide.toRoutine 8) ((indexed true).bank 19)))

theorem lane_call {I : Inputs} {ids : List ℕ} {u : Wide}
    (dir : DirStored10 d u.heap I.points) (pkt : Packet10 d u.heap (u.reg 0) (I.side b) ids) :
    ∃ t, ((indexed b).bank 19).Runs u t (87*(I.side b).length+364) (u.size+3*(I.side b).length+13) ∧
      Indexed d I b u.heap t.heap (t.reg 0) (t.reg 10) ∧
      t.reg 16 = u.reg 16 ∧ t.reg 17 = u.reg 17 ∧ t.reg 18 = u.reg 18 := by
  obtain ⟨t,go,rep⟩ := indexed_runs d I b (u.base (K:=19) (R:=16)) ids dir pkt
  have call := (indexed b).bank_runs (u.extra (K:=19) (R:=16)) go
  rw [Store.extend_base] at call
  have lo (i : Fin 16) :
      (t.extend (u.extra (K:=19) (R:=16))).reg (Fin.castAdd 19 i) = t.reg i := by
    simp [Store.extend]
  have hi (i : Fin 19) :
      (t.extend (u.extra (K:=19) (R:=16))).reg (Fin.natAdd 16 i) = u.reg (Fin.natAdd 16 i) := by
    simp [Store.extend,Store.extra]
  exact ⟨_,call,by rw [show (0 : Fin 35) = Fin.castAdd 19 (0 : Fin 16) from rfl,
    show (10 : Fin 35) = Fin.castAdd 19 (10 : Fin 16) from rfl,lo,lo];exact rep,hi 0,hi 1,hi 2⟩

theorem both_runs (d : Directory) (I : Inputs) (s : Wide) (a b : List ℕ)
    (dir : DirStored10 d s.heap I.points) (left : Packet10 d s.heap (s.reg 0) I.left a)
    (right : Packet10 d s.heap (s.reg 1) I.right b) :
    ∃ t m, both.Runs s t (87*(I.left.length+I.right.length)+737)
        (s.size+3*(I.left.length+I.right.length)+26) ∧
      Indexed d I false s.heap m (t.reg 17) (t.reg 18) ∧
      Indexed d I true m t.heap (t.reg 0) (t.reg 10) := by
  let u := s.put 16 (s.reg 1)
  obtain ⟨q,go,l,save,_⟩ := lane_call (u:=u) (b:=false) (ids:=a) dir left
  let v := ((q.put 17 (q.reg 0)).put 18 (q.reg 10)).put 0 (q.reg 16)
  have move : (switchSide.toRoutine 8).Runs q v 5 q.size := (Step.sound _ _ rfl).1
  have cur : v.reg 0 = s.reg 1 := by simp +decide [v,Store.put,save,u]
  have pkt : Packet10 d v.heap (v.reg 0) I.right b := by
    rw [cur];exact packet_keep l.keep right
  obtain ⟨t,two,r,_,p,n⟩ := lane_call (u:=v) (b:=true) (ids:=b) (dir_keep l.keep dir) pkt
  have sz := go.output_size
  change q.size ≤ s.size + 3*I.left.length + 13 at sz
  have vsz : v.size = q.size := rfl
  refine ⟨_,q.heap,(Routine.seq_runs 8 (rCopy_runs s 1 16)
    (Routine.seq_runs 8 go (Routine.seq_runs 8 move two))).mono ?_ ?_,?_,r⟩
  · simp [Inputs.side];omega
  · simp [Inputs.side,show u.size = s.size from rfl];omega
  rw [p,n]
  simpa +decide [v,u,Store.put] using l

end InitLane

end DCH.Unified.Merger.DisjointCore

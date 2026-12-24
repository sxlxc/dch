module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseTravel
import Mathlib.Tactic

/-! Inspect the boundary locators and install a new shortcut only if they have a nonempty interior. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.AdjacentRun
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}


def testNext : Micro := .read 0 1 5

def place (d : Bool) : Code :=
  ifEq 0 1 (.skip 16 10) (.seq 8 (testNext.toRoutine 8)
    (ifEq 5 1 (.skip 16 10) (Fuse.install d)))

def process (d : Bool) : Code := .seq 8 (strip d) (place d)

theorem next_test (lo : s.reg 0 = .ptr l.addr)
    (read : ∃ row, s.heap.lookup l.addr = some row ∧ row 1 = .ptr v.addr) :
    (testNext.toRoutine 8).Runs s (s.put 5 (.ptr v.addr)) 1 s.size := by
  obtain ⟨_,rd,nxt⟩ := read
  exact (Step.sound _ _ (by simp [testNext,Step.exec,lo,rd,nxt])).1

variable {us : List Loc} {src dst : Data}

def Born (src dst : Data) (h g : Heap) (root : ℕ) (d : Bool) (us : List Loc) (t : Mem) :=
  (us.length ≤ 2 ∧ dst = src ∧ g = h) ∨
    ∃ l mid r c k, us = (l::mid)++[r] ∧ mid ≠ [] ∧
      Model src h root d (wipe us l) (wipe us r) (mid.map (wipe us)) [] (src.cuts d) k c g ∧
      dst = result src d (src.cuts d) c (mid.map (wipe us)) ∧ t.reg 9 = .ptr c.addr

structure Installed (src dst : Data) (h g : Heap) (root : ℕ) (d : Bool) (us : List Loc)
    (t : Mem) : Prop where
  born : Born src dst h g root d us t
  state : State dst root g
  links : ∀ b, Links g root b (dst.cuts b)
  compressed : Compressed dst g t.heap

theorem place_large (fr : Frame src h root d (vs.map (wipe us)) [] (src.cuts d) s.heap)
    (links : ∀ b, Links h root b (src.cuts b))
    (lane : src.lane d = pre ++ wipe us l::(vs.map (wipe us) ++ wipe us r::tail))
    (shape : us = (l::vs)++[r]) (nonempty : vs ≠ [])
    (lo : s.reg 0 = .ptr l.addr) (hi : s.reg 1 = .ptr r.addr) (tag : s.reg 2 = .ptr root) :
    ∃ t dst g, (place d).Runs s t 70 (s.size+3) ∧
      Installed src dst h g root d us t ∧
      t.reg 0 = .ptr l.addr ∧ t.reg 1 = .ptr r.addr ∧ t.reg 2 = .ptr root := by
  have ne : l.addr ≠ r.addr := ends_ne (l:=wipe us l) (r:=wipe us r) fr.state lane
  have some_ : vs.map (wipe us) ≠ [] := by simpa using nonempty
  let first := (vs.map (wipe us)).head some_
  let last := (vs.map (wipe us)).getLast some_
  have head : (vs.map (wipe us)).head? = some first := List.head?_eq_some_head _
  have final : (vs.map (wipe us)).getLast? = some last := List.getLast?_eq_some_getLast _
  obtain ⟨ys,inside⟩ := List.head?_eq_some_iff.mp head
  have nxt : first.addr ≠ r.addr := ends_ne fr.state (d:=d) (l:=first) (r:=wipe us r)
    (pre:=pre++[wipe us l]) (vs:=ys) (tail:=tail) (by simp [lane,inside])
  have a := fr.prepared lane head final
  obtain ⟨row,rd,_,next⟩ := a.left
  have go := next_test lo (v:=first) ⟨row,rd,next⟩
  let u := s.put 5 (.ptr first.addr)
  have lt : s.reg 0 ≠ s.reg 1 := by simp [lo,hi,ne]
  have gt : u.reg 5 ≠ u.reg 1 := by
    change Word.ptr first.addr ≠ s.reg 1
    simp [hi,nxt]
  obtain ⟨t,c,run,out,ptr,left,right,rootReg⟩ := install_runs (s:=u) a lo hi tag
  have west : (wipe us l).shortcut = none := ite_eq_left (by simp [shape])
  have east : (wipe us r).shortcut = none := ite_eq_left (by simp [shape])
  obtain ⟨_,_,model,compressed⟩ := from_frame fr out lane west east head final
  have span : src.lane d = Chord.span pre (wipe us l) (vs.map (wipe us)) (wipe us r) tail :=
    by simp [lane,Chord.span]
  have full := ifEq_false (P:=Routine.skip 16 10) lt
    (Routine.seq_runs 8 go (ifEq_false (P:=Routine.skip 16 10) gt run))
  exact ⟨t,_,_,full.mono (by decide) (by simp [u,Store.size,Store.put]),
    ⟨.inr ⟨l,vs,r,c,_,shape,nonempty,model,rfl,ptr⟩,model.state fr.state span some_,
       model.links fr.state span some_ links,compressed⟩,left,right,rootReg⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.AdjacentRun

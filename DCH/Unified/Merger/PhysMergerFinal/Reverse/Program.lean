module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Preserve
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion CertRefine ArchiveWindow
open DCH.Unified.JoinDelete Cleanup

open Launch (oldInner edited family)
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h₀ f₀ : Heap} {src out : Memory}
  {w : Work root I J K G u b flip p xs h₀ f₀ src out} {τ : Params}
  {tab : CandidateTable (edited w τ)} {h g f base : Heap} {v m : Word} {es : List Entry}


open Second Refine MergerCharges
open Second.Direction (Keeps bit)

variable {s t : State} {ys zs : List SiteData} {raw : List (BandAt w τ)}
  {blocks : List (Block w τ tab)} {frame : Heap} {pins : List ℕ}

def prep : Machine := .seq (port 27) (rClear (slot (cell 31))) (rClear (slot (cell 32)))
def beginSweep (b : Bool) : Machine := .seq (port 27) prep (load b)

def program (b : Bool) : Refine.Code :=
  .seq (Refine.main (port 27)) ((beginSweep b).bank (R_win+R_tp)) refineCellRoutine

def setup (len : ℕ) (ys : List SiteData) := 397*len + buildCost ys + 33

theorem beginSweep_runs
    (stack : Stack (fun j band => Rooted j f w.data (!b) τ band)
      f (Plain τ) s.heap (saved s (arg 3)) raw.reverse zs blocks.reverse pins)
    (zero : saved s (arg 9) = .nil) :
    ∃ t ys k, (beginSweep b).Runs s t k (s.size + capacity ys) ∧
      Loaded w.data b τ f zs blocks t ys ∧ pins.Perm (ys.reverse.flatMap descriptors) ∧
      bit t = Direction.first (interiorBands raw) false ∧ Keeps s t ∧
      k + archiveReserve ys ≤ setup raw.length ys := by
  let v := (s.put (slot (cell 31)) .nil).put (slot (cell 32)) .nil
  have first : prep.Runs s v 3 s.size :=
    (Routine.seq_runs (port 27) (rClear_runs s _) (rClear_runs _ _)).mono le_rfl (max_le le_rfl le_rfl)
  have kept (k : Fin R_core) (a : k.val ≠ (cell 31).val) (b : k.val ≠ (cell 32).val) :
      saved v k = saved s k := by
    simp only [v,reg_saved,Store.put,Function.update_of_ne (slots_ne a),Function.update_of_ne (slots_ne b)]
  have cleared : saved v (cell 31) = .nil := by
    simp only [v,reg_saved,Store.put,Function.update_self,Function.update_of_ne
      (slots_ne (by decide : (cell 31).val ≠ (cell 32).val))]
  have bitOff : bit v = false := by simp [v,bit,reg_saved,Store.put]
  rw [←kept (arg 3) (by decide) (by decide)] at stack
  obtain ⟨t,ys,k,go,built,perm,flag,bank,pay⟩ :=
    load_runs (s:=v) stack ((kept _ (by decide) (by decide)).trans zero) cleared
  rw [bitOff] at flag
  refine ⟨t,ys,_,(Routine.seq_runs (port 27) first go).mono le_rfl
    (max_le (Nat.le_add_right ..) le_rfl),built,perm,flag,Keeps.trans (t:=v) ?_ bank,?_⟩
  · rintro i (rfl|rfl|rfl) <;> exact kept _ (by decide) (by decide)
  unfold setup
  omega

abbrev windows (w : Work root I J K G u b flip p xs h₀ f₀ src out) (τ : Params) :=
  sharpWindows (edited w τ) (roof w τ)

structure Swept (w : Work root I J K G u b flip p xs h₀ f₀ src out) (τ : Params)
    (base : Heap) (raw : List (BandAt w τ)) (tab : CandidateTable (edited w τ))
    (s t : State) (k : ℕ) where
  f : Heap
  frame : Heap
  zs : List SiteData
  ys : List SiteData
  edit : List SiteData
  blocks : List (Block w τ tab)
  pins : List ℕ
  events : List (PhaseEvent (edited w τ) (oldInner w τ) (RevFamily w τ))
  ops : List (ℕ × ℕ)
  stack : Stack (fun j band => Rooted j f w.data (!b) τ band)
    f (Plain τ) s.heap (saved s (arg 3)) raw.reverse zs blocks.reverse pins
  region : Region f base (zs.reverse.flatMap payloadRows ++ pins)
  sites : Region frame base (zs.reverse.flatMap SiteData.ids)
  direction : bit t = Direction.first (interiorBands raw) false
  keep : Keeps s t
  retained : SavedFeed frame t zs.reverse
  closed : ClosedFeed frame t edit
  models : blocks.Forall₂ (CandidateModels (!b) τ) ys
  forest : Refine.Forest (windows w τ) τ (jobs blocks ys) edit events
  segments : Segments τ (roof w τ) blocks edit
  count : edit.length = blocks.length + events.length
  trace : TreeBill.Trace (archiveReserve ys) (archiveReserve edit) ops
  fees : ∀ op ∈ ops, op.2 = Refine.opFee
  length : ops.length = blocks.length + 2*events.length
  price : ∃ build ≤ k, build + archiveReserve ys ≤ setup raw.length ys ∧
    k - build ≤ (ops.map Prod.fst).sum + Refine.fixedCost*ops.length +
      C_slice*reverseFuel raw blocks + 2

set_option maxHeartbeats 1100000 in
theorem assemble_runs (a : Access w τ) (rep : Repaired raw) (p : rep.Packet xs.length)
    (inc : Seed.Contains w.ext base) (sheet : Sheet w.data (!b) base s.heap es)
    (fit : List.Forall₂ (Fits τ) raw.reverse es) (head : saved s (arg 3) = Reverse.cur es)
    (zero : saved s (arg 9) = .nil) (tab : CandidateTable (edited w τ)) (scratch : Refine.Scratch) :
    ∃ t e k, (program b).Runs (Refine.packed s scratch) (Refine.packed t e) k
      (s.size + slack xs.length raw.length) ∧ Nonempty (Swept w τ base raw tab s t k) := by
  obtain ⟨f,zs,blocks,pins,stack,reg⟩ := assemble a.context rep inc sheet fit tab
  rw [←head] at stack
  obtain ⟨v,ys,i,go,built,perm,flag,bank,pay⟩ := beginSweep_runs stack zero
  obtain ⟨frame,region,layout⟩ := built.layout (reg.perm (perm.append_left _))
  obtain ⟨cap,space⟩ := bounds rep p stack reg region built.models
  obtain ⟨P,ok,ready⟩ := maintained a (fun _ _ lk => region.keep _ _ (inc _ _ lk)) rep p
    stack.shape built layout cap (windows w τ)
  obtain ⟨t,e,edit,events,k,ops,last,_,fixed,closed,forest,trace,fees,len,bound⟩ :=
    refineCell_runs ok ready scratch
  obtain ⟨eq,count⟩ := jobs_sites built.models
  rw [eq,Engine.reverse_reserve] at trace
  rw [count] at len
  obtain ⟨g,held,pushed,_⟩ := built.retained
  obtain ⟨_,split,_⟩ := layout.1
  have savedFeed := save_feed held pushed split fixed closed
  have first := (beginSweep b).bank_runs scratch go
  have call := Routine.seq_runs (Refine.main (port 27)) first last
  refine ⟨t,e,_,call.mono le_rfl (max_le (Nat.add_le_add_left space _) le_rfl),
    ⟨⟨f,frame,zs,ys,edit,blocks,pins,events,ops,stack,reg,region,?_,bank.trans ?_,
      savedFeed,closed,built.models,forest,Second.segments built.models forest,
      by rw [forest.count,count],trace,fees,len,i,by omega,pay,by omega⟩⟩⟩
  · rw [bit,fixed _ (by decide)];exact flag
  rintro i (rfl|rfl|rfl) <;> exact fixed _ (by decide)

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse

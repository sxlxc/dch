module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Marked.Access
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Cost
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Ordinary
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Indexed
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

def program (b : Bool) : Refine.Code :=
  .seq (main (port 27)) ((beginSweep b).bank (R_win+R_tp))
    (.seq (main (port 27)) Marked.pass
      (.seq (main (port 27)) Marked.indexed (Index.restore.bank (R_win+R_tp))))

def slack (size m : ℕ) := Reverse.slack size m + size + 2

def clipped (w : Work root I J K G u b flip p xs h₀ f₀ src out) (τ : Params)
    (raw : List (BandAt w τ)) :=
  bandVolume (UpperChain (roof w τ)) raw

def preCost (m n visible : ℕ) :=
  (n+2) * (Marked.pivotCost + 17) + (2 * Ribbon.unitCost) * visible + m * (19 + 2 * Ribbon.unitCost) + 15

theorem costs (rep : Repaired raw) (p : rep.Packet xs.length)
    {s' : State}
    (stack : Stack (fun j band => Rooted j f w.data (!b) τ band)
      f (Plain τ) s'.heap (saved s' (arg 3)) raw.reverse zs blocks.reverse pins)
    (models : blocks.Forall₂ (CandidateModels (!b) τ) ys) :
    let js := jobs blocks ys
    Index.count js ≤ xs.length + 2 ∧
    1+(9+Marked.bill js+1+(1+1+(17*Index.count js+1))) ≤
      preCost raw.length xs.length (clipped w τ raw) := by
  intro js
  have small : Index.count js ≤ xs.length + 2 := by
    rw [Index.count,Index.sites,(jobs_sites models).1,List.map_reverse,List.sum_reverse]
    exact (stack.shape.source_size rep p models).1
  have width : Index.widths js ≤ clipped w τ raw := by
    have eq : Index.widths js = (js.map (allowance (UpperChain (roof w τ)))).sum := by
      change Index.widths (jobs blocks ys) = ((jobs blocks ys).map _).sum
      generalize blocks = bs at models ⊢
      clear stack small js
      simp only [Index.widths,jobs,List.map_reverse,List.sum_reverse]
      induction models with
      | nil => rfl
      | cons _ _ ih =>
        rw [List.zipWith_cons_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih]
        rfl
    rw [eq]
    exact stack.shape.band_allowance models _
  have len : js.length = blocks.length := (jobs_sites models).2
  have := stack.length
  have use := Nat.mul_le_mul_right (19 + 2 * Ribbon.unitCost) (show js.length ≤ raw.length by omega)
  have := Nat.mul_le_mul_left (2 * Ribbon.unitCost) width
  have le := Nat.mul_le_mul_right (Marked.pivotCost + 17) small
  refine ⟨small,?_⟩
  simp only [Marked.bill,preCost,Nat.mul_add] at le use ⊢
  rw [Nat.mul_comm (Index.count js) 17] at le
  omega

theorem prepared_names (built : Loaded w.data b τ base zs blocks s ys) :
    ReadyNames w.data b (jobs blocks ys) := by
  intro j m
  have mem := List.mem_map_of_mem (f:=Refine.Job.z) m
  rw [(jobs_sites built.models).1] at mem
  obtain ⟨_,_,z,rfl,model⟩ := from_jobs built.models m
  have mz : z ∈ ys := List.mem_reverse.mp mem
  change Referenced w.data b z
  obtain ⟨_,_,_,found⟩ := built.retained
  obtain ⟨lo,hi⟩ := built.ends _ mz
  obtain ⟨one,two⟩ := built.lines _ mz
  exact ⟨by simpa using model.2.2.2.2.1,(found z mz).1,
    .inl ⟨by simpa using lo,model.1.1,one⟩,
    .inl ⟨by simpa using hi,model.2.1.1,two⟩,
    keys_of_candidate (built.flags _ (List.mem_reverse.mpr mz)).1.keys⟩

structure Price {i : ℕ} (sw : Swept w τ base raw tab s t i) (k : ℕ) : Prop where
  references : References w.data b sw.edit
  construction : i + archiveReserve sw.ys ≤ setup raw.length sw.ys
  bound : k ≤ i + (sw.ops.map Prod.fst).sum + Index.stepFee*sw.ops.length +
    Wing.C_clip_step * clipped w τ raw + preCost raw.length xs.length (clipped w τ raw)

private theorem retained {frame : Heap} {v : State} {edit : List SiteData}
    (built : Loaded w.data b τ f zs blocks v ys)
    (layout : Refine.Layout frame v (jobs blocks ys) [])
    (fixed : ∀ i : Fin R_core, 10 ≤ i.val → i ≠ cell 30 → saved t i = saved v i)
    (closed : ClosedFeed frame t edit) :
    SavedFeed frame t zs.reverse := by
  obtain ⟨_,held,pushed,_⟩ := built.retained
  obtain ⟨_,split,_⟩ := layout.1
  let q := v.put (slot (cell 30)) (saved t (cell 30))
  have same (i : Fin R_core) (h : i ≠ cell 30) : saved q i = saved v i := by
    simp only [q,reg_saved,Store.put,Function.update_of_ne (slots_ne (Fin.val_ne_of_ne h))]
  rw [←same (cell 31) (by decide)] at held
  apply Reverse.save_feed (v:=q) held pushed split _ closed
  intro i hi
  by_cases e : i = cell 30
  · subst i;simp [q,reg_saved,Store.put]
  exact (fixed i hi e).trans (same i e).symm

set_option maxHeartbeats 1200000 in
theorem assemble_runs (a : Marked.Access w τ) (rep : Repaired raw) (p : rep.Packet xs.length)
    (inc : Seed.Contains w.ext base) (sheet : Sheet w.data (!b) base s.heap es)
    (fit : List.Forall₂ (Fits τ) raw.reverse es) (head : saved s (arg 3) = Reverse.cur es)
    (zero : saved s (arg 9) = .nil) (tab : CandidateTable (edited w τ)) (scratch : Refine.Scratch) :
    ∃ t e k, (program b).Runs (Refine.packed s scratch) (Refine.packed t e) k
      (s.size + slack xs.length raw.length) ∧
      ∃ i, ∃ sw : Swept w τ base raw tab s t i, Price sw k ∧ sw.zs = es.filterMap Entry.stationary := by
  obtain ⟨f,zs,blocks,pins,stack,reg,parked⟩ := assemble_kept a.context rep inc sheet fit tab
  rw [←head] at stack
  obtain ⟨v,ys,i,go,built,perm,flag,bank,pay⟩ := beginSweep_runs stack zero
  obtain ⟨frame,region,layout⟩ := built.layout (reg.perm (perm.append_left _))
  obtain ⟨cap,space⟩ := bounds rep p stack reg region built.models
  obtain ⟨u,d,g,aux,o,pre,ready,eng,live⟩ :=
    Marked.prepare_all a (fun _ _ lk => region.keep _ _ (inc _ _ lk)) rep p stack.shape built layout cap scratch
  obtain ⟨r,e,edit,events,k,ops,last,_,fixed,feed,forest,trace,fees,len,bound,carry⟩ :=
    eng.runs (windows w τ) live d
  obtain ⟨t,undo,closed,held⟩ := ready.restore feed fixed
  obtain ⟨eq,count⟩ := jobs_sites built.models
  rw [eq,DisjointCoreTwoPhase.Engine.reverse_reserve] at trace
  rw [count] at len
  have savedFeed := retained built layout held closed
  have first := (beginSweep b).bank_runs scratch go
  have back := Routine.seq_runs (main (port 27)) last (Index.restore.bank_runs e undo)
  have call := Routine.seq_runs (main (port 27)) first (Routine.seq_runs (main (port 27)) pre back)
  obtain ⟨small,money⟩ := costs rep p stack built.models
  have limit : s.size + Reverse.slack xs.length raw.length + Index.count (jobs blocks ys) ≤
      s.size + slack xs.length raw.length := by unfold slack;omega
  refine ⟨t,e,_,call.mono le_rfl ?_,i,
    ⟨f,frame,zs,ys,edit,blocks,pins,events,ops,stack,reg,region,?_,bank.trans ?_,
      savedFeed,closed,built.models,forest,Second.segments built.models forest,
      by rw [forest.count,count],trace,fees,len,i,le_rfl,pay,by omega⟩,⟨carry (prepared_names built),pay,?_⟩,parked⟩
  · have size : r.size ≤ s.size + Reverse.slack xs.length raw.length + Index.count (jobs blocks ys) :=
      last.output_size
    omega
  · rw [bit,held _ (by decide) (by decide)];exact flag
  · rintro i (rfl|rfl|rfl) <;> exact held _ (by decide) (by decide)
  change i + 1 + (9 + Marked.bill (jobs blocks ys) + 1 +
    (k + 1 + (17 * Index.count (jobs blocks ys) + 1))) ≤
    i + (ops.map Prod.fst).sum + Index.stepFee * ops.length +
      Wing.C_clip_step * bandVolume (UpperChain (roof w τ)) raw + preCost _ _ _
  omega

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Indexed

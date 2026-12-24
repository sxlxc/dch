module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPinDetach
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinEraseRun
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinReverseCover
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPinRoute
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPinChanges
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Range.Lead
import Mathlib.Tactic


@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)

open Overlay Historical PhysMergerStep
open CertRefine.Seed (Contains)
open DisjointCoreBack.Hull
open Start.Probe (TableWidth TableMem)
open TwoPhaseEngine.FrontWire (Source Load)
namespace OpenPin
open PinUndo
variable {d : Bool} {z : SiteData} {τ : Params}

open TieBookWrapper (Row)
variable {m : Reader} {vs' : View} {v : Loc} {g before : Heap}
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

open PinCourse Set SpineCore.Init
variable {x : Data} {w : Loc} {t : Params} {A : Inputs} {c : Columns}


variable {y : Data} {r : Signals} {ys zs pre post : List SiteData}
  {F : Loc → Loc} {dst : Heap} {i : ℕ}

theorem purge (gr : Graph y i dst) (via : Linked y g (!b))
    (lane : y.lane (!b) = (job.x.lane (!b)).map F)
    (keep : ∀ v ∈ job.x.lane (!b), (F v).shortcut = v.shortcut)
    (addr : ∀ v, (F v).addr = v.addr) (cache : ∀ v, (F v).cache = v.cache)
    (cut : spine job.x = (pre ++ ys) ++ (job.rows.map Prod.snd ++ (zs ++ post)))
    (left : ∀ z ∈ ys, z.polarity = b)
    (right : ∀ z ∈ zs, z.polarity = b) (req : Request r ys zs) :
    ∃ k, Runs r g k ∧ Detached job.x y h g k (ys ++ zs) := by
  obtain ⟨_,_,after⟩ := job.post.slab
  obtain ⟨_,_,_,live,ov⟩ := after.input
  obtain ⟨t,⟨_,cert,_⟩,m,paired,cols,past,_⟩ :=
    (after.logical.geometry.and ((models after.logical).and
      ((History.from_logical after.logical (!b)).and job.post.links))).exists
  have model : Cross.Model t (painted t I K) I job.x cols :=
    ⟨m.cert,m.pad,m.nest,⟨ov.nonempty,ov.streams,past.order,past.bounds⟩,m.strip⟩
  have unique := SpineBack.unique live.origin.choose_spec.1
  have nd : (y.lane (!b)).Nodup := (via.2 (same _ _)
    (show Split g g ∅ from ⟨Finmap.union_empty.symm,fun _ _ => Finmap.notMem_empty⟩)).nd
  have mp := mapping live.graph gr lane keep addr cache nd
  have west : ∃ vs, Segment job.x y h g false ys (r 3) (r 4) (r 5) vs := by
    rcases req.low with ⟨rfl,c,a,e⟩ | ⟨z,z',ln,rfl,kind,ml,a,e,w⟩
    · rw [a,e,c]
      exact ⟨[],inactive_side⟩
    have adj : spine job.x = pre ++ z::z'::(job.rows.map Prod.snd ++ (zs ++ post)) := by
      simpa using cut
    have one := left z (by simp)
    have two := left z' (by simp)
    have small := span cert live.graph model paired adj one two
    have s := high live.graph model (z:=z') (by simp [adj]) two kind ml
    obtain ⟨vs,go⟩ := mp.westward via small s
    rw [a,e,w]
    exact ⟨_,go.segment adj one two live.graph model unique past.assigned⟩
  have east : ∃ vs, Segment job.x y h g true zs (r 6) (r 7) (r 8) vs := by
    rcases req.high with ⟨rfl,c,a,e⟩ | ⟨z,z',ln,rfl,kind,ml,a,e,w⟩
    · rw [a,e,c]
      exact ⟨[],inactive_side⟩
    have adj : spine job.x = ((pre ++ ys) ++ job.rows.map Prod.snd) ++ z::z'::post := by
      simpa using cut
    have one := right z (by simp)
    have two := right z' (by simp)
    have small := span cert live.graph model paired adj one two
    have s := low live.graph model (z:=z) (by simp [adj]) one kind ml
    obtain ⟨vs,go⟩ := mp.eastward via small s
    rw [a,e,w]
    exact ⟨_,go.segment adj one two live.graph model unique past.assigned⟩
  obtain ⟨_,e⟩ := east
  obtain ⟨_,w⟩ := west
  exact both req w e

end OpenPin
end DCH.Unified.Merger.PhysMergerFinal.Finish

module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPinRequest
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPinReach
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


variable {y : Data} {k n : Heap} {ys zs : List SiteData}
theorem Detached.append (a : Detached x y h g k ys) (b : Detached x y h k n zs) :
    Detached x y h g n (ys ++ zs) := by
  refine ⟨more a.mask b.mask,a.writes.append b.writes,?_⟩
  intro v mv row rd z mz hit s lk ptr
  rcases List.mem_append.mp mz with my|mz
  · have mem := Finmap.mem_of_lookup_eq_some lk
    rw [←Finmap.mem_keys,b.mask.keys,Finmap.mem_keys] at mem
    obtain ⟨q,rq⟩ := Finmap.mem_iff.mp mem
    obtain ⟨u,ru,change⟩ := b.writes _ _ rq
    cases Option.some.inj (lk.symm.trans ru)
    rcases change with rfl | ⟨eq,_⟩
    · exact a.clear v mv row rd z my hit _ rq ptr
    simp [eq] at ptr
  exact b.clear v mv row rd z mz hit _ lk ptr

theorem both {r : Signals} {vs ws : List Loc} (req : Request r ys zs)
    (one : Segment x y h g false ys (r 3) (r 4) (r 5) vs)
    (two : Segment x y h g true zs (r 6) (r 7) (r 8) ws) :
    ∃ k, Runs r g k ∧ Detached x y h g k (ys ++ zs) := by
  exact ⟨_,active req.flag one.route two.route one.start two.start,
    one.applied.append (two.later one.applied.mask).applied⟩

variable {east : Bool} {ln : Line} {vs : List Loc}
  {z' : SiteData} {pre tail : List SiteData} {base : Heap}

theorem Reach.segment (at_ : spine x = pre ++ z::z'::tail)
    (side : z.polarity = d) (side' : z'.polarity = d)
    (gr : Graph x root base) (model : Cross.Model t A I x c)
    (unique : ((spine x).map SiteData.addr).Nodup) (old : Assigned x t c h)
    (reach : Reach x y d t (c.lo z) (c.hi z') g east ln vs) :
    Segment x y h g east [z,z'] (.ptr z.addr) (.ptr z'.addr) (.ptr ln.b.addr) vs := by
  refine ⟨reach.route,reach.initial.symm,
    ⟨.inr ⟨z,by simp,rfl⟩,.inr ⟨z',by simp,rfl⟩⟩,?_⟩
  intro v mv row rd a ma ptr
  rcases old v mv row rd with no|⟨en,s,ms,hit,pos,diff⟩
  · exact Word.noConfusion (no.symm.trans ptr)
  have mem : a ∈ spine x := by simp [at_];simp at ma;tauto
  have eq : a = s := List.inj_on_of_nodup_map unique mem ms (Word.ptr.inj (ptr.symm.trans hit))
  subst s
  have act : a.polarity = d := by simp at ma;rcases ma with rfl|rfl <;> assumption
  have lane : v ∈ x.lane v.side := by
    obtain ⟨d,md⟩ : ∃ d, v ∈ x.lane d :=
      (List.mem_append.mp mv).elim (fun n => ⟨false,n⟩) (fun n => ⟨true,n⟩)
    rwa [lane_side gr md]
  rw [act] at diff
  have dir : v.side = (!d) := by cases e : v.side <;> rw [e] at diff <;>
    cases d <;> first | rfl | contradiction
  rw [dir] at lane
  refine ⟨reach.cover v lane en (subset model at_ ma pos),?_⟩
  simp at ma;rcases ma with rfl|rfl <;> simp

end OpenPin
end DCH.Unified.Merger.PhysMergerFinal.Finish

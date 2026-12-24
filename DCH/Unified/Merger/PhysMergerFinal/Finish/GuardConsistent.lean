module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GuardEndpoint
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GuardJoined
import Mathlib.Tactic

/-! The physical splitter certifies order and geometry independently of the perturbation parameter. -/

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
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}


open DisjointCoreCreate Relabel Refine
namespace GuardLift

variable {z : SiteData} {d : Bool} {e : BoundRec} {x x' : Data} {tags : Links}
  {v : Loc} {vs : List Loc} {w : Option Loc} {rt : Option ℕ} {c : Cut}


open Historical Exchange PhysMergerStep
open Launch (oldInner oldOuter edited family)
variable {S V T : Finset Point} {H : Finset Shortcut} {tab : CandidateTable S}
  {view : SpliceView} {l r : SiteEnd S V H} {high : Bool}

open Stamp
open SplitterFast (fastSplitter)
open CertRefine
variable {a₀ : SiteEnd S V H} {U W : Finset Point} {L : Finset Shortcut} {n : ℕ}
  {old : ProtectedColoring n} {blue red : Option Point} {r₀ : Exchange.Record tab V H}
  {us : List (SiteInput S)} {ws : List (SiteInput U)}

variable {g : Heap} {z' : SiteData} {u' : Loc} {ℓ ℓ' : Line} {e' : BoundRec}
  {w' : Option Loc} {c' : Cut}

theorem inner_eq {xs ys : List Loc} (m : xs ⊆ job.data.lane d) (n : ys ⊆ job.data.lane d)
    (eq : xs.map (fun v => Word.ptr v.cache) = ys.map (fun v => Word.ptr v.cache)) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using eq.symm
  | cons v xs ih =>
    cases ys with
    | nil => contradiction
    | cons w ys =>
      obtain ⟨a,t⟩ := List.cons.inj eq
      have e := lookup_cache (m List.mem_cons_self) (n List.mem_cons_self) (Word.ptr.inj a)
      exact congrArg₂ List.cons e (ih (fun _ q => m (.tail _ q)) (fun _ q => n (.tail _ q)) t)

/-- Two descriptions of the same physical record agree on its geometry and admit
the same colors. The heap partition and potential may use different witnesses. -/
structure Same (z z' : SiteData) : Prop where
  inner : z.inner = z'.inner
  keys : z.keys = z'.keys
  lo : z.lo = z'.lo
  hi : z.hi = z'.hi
  handle : z.handle = z'.handle
  tree : ∃ c, fastSplitter.closed z.handle z.entries c z.splitterPhi z.storage
  permits : ∀ c, fastSplitter.closed z.handle z.entries c z.splitterPhi z.storage →
    fastSplitter.closed z'.handle z.entries c z'.splitterPhi z'.storage

theorem Same.transport (same : Same z z') (row : History.Corresponds τ r₀ z) :
    History.Corresponds τ r₀ z' := by
  exact ⟨same.lo ▸ row.low,same.hi ▸ row.high,same.inner ▸ row.points⟩

theorem consistent (old : Referenced job.data d z) (new_ : Referenced job.data d z')
    (u : LinkedSite g z) (v : LinkedSite g z') (eq : z.addr = z'.addr) : Same z z' := by
  obtain ⟨_,_,_,_,lk⟩ := u.header
  obtain ⟨_,_,_,_,rd⟩ := v.header
  rw [eq] at lk
  have th := Option.some.inj (lk.symm.trans rd)
  have handle : z.handle = z'.handle := congrFun th 4
  obtain ⟨c,tree⟩ := u.splitter
  obtain ⟨d',alt⟩ := v.splitter
  rw [←handle] at alt
  have agree := (compare tree alt u.tree v.tree).1
  have l := old.keys.length_eq
  have r := new_.keys.length_eq
  have keys : z.keys = z'.keys := by
    have one : z.entries.map Prod.fst = z.keys := List.map_fst_zip (by simp [l])
    have two : z'.entries.map Prod.fst = z'.keys := List.map_fst_zip (by simp [r])
    exact one.symm.trans ((congrArg (List.map Prod.fst) agree).trans two)
  have inner : z.inner = z'.inner := by
    have one : z.entries.map Prod.snd = z.inner.map (fun v => Word.ptr v.cache) :=
      List.map_snd_zip (by simp [l])
    have two : z'.entries.map Prod.snd = z'.inner.map (fun v => Word.ptr v.cache) :=
      List.map_snd_zip (by simp [r])
    exact inner_eq old.span.subset new_.span.subset
      (one.symm.trans ((congrArg (List.map Prod.snd) agree).trans two))
  have low : z.lo.addr = z'.lo.addr := Word.ptr.inj (congrFun th 2)
  have high : z.hi.addr = z'.hi.addr := Word.ptr.inj (congrFun th 3)
  have lines : ∀ l, l ∈ z.lo.line ∨ l ∈ z.hi.line → ∀ r, r ∈ z'.lo.line ∨ r ∈ z'.hi.line →
      l.addr = r.addr → lineRow l = lineRow r := by
    intro l ml r mr ad
    have lk := u.lines _ ml
    rw [ad] at lk
    exact Option.some.inj (lk.symm.trans (v.lines _ mr))
  refine ⟨inner,keys,end_equal old.lo new_.lo low ?_ (fun l ml r mr => lines l (.inl ml) r (.inl mr)),
    end_equal old.hi new_.hi high ?_ (fun l ml r mr => lines l (.inr ml) r (.inr mr)),
    handle,u.splitter,?_⟩
  · have lk := u.low
    rw [low] at lk
    exact Option.some.inj (lk.symm.trans v.low)
  · have lk := u.high
    rw [high] at lk
    exact Option.some.inj (lk.symm.trans v.high)
  intro c tree
  rw [←handle]
  exact (compare tree alt u.tree v.tree).2

end GuardLift
end DCH.Unified.Merger.PhysMergerFinal.Finish

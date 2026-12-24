module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RecordPlan
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Redemption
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
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}

namespace Block
open Retiring
variable {r : Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)


open ArchivePath (Walk)
open Traversal (allowance)


/-- A recorded head and the next fields determine the physical feed.
This permits billing a machine run picked at one perturbation using
a passage at a different perturbation. -/
private theorem same {l r : List ℕ} {j : Fin 10} (a : Walk h j l) (b : Walk h j r)
    (eq : front l = front r) : l = r := by
  induction l generalizing r with
  | nil => cases r <;> first | rfl | contradiction
  | cons i l ih =>
    cases r with
    | nil => contradiction
    | cons j r =>
      obtain rfl := Word.ptr.inj (show Word.ptr i = .ptr j from eq)
      obtain ⟨q,m,v⟩ := a.1
      obtain ⟨z,n,w⟩ := b.1
      obtain rfl := Option.some.inj (m.symm.trans n)
      exact congrArg (i :: ·) (ih a.2 b.2 (v.symm.trans w))

variable {level : Params}
  {f₁ : First a (middle r) elapsed level}
  (d : Passage f₁ s y events div initial final work)

theorem Routed.same_feeds (edit : PerturbedEdit I K b p xs J G flip)
    (search : Bridge.Searches job events div) : feeds q.pass = feeds d := by
  funext i
  exact same (feed_paths edit search q.geo q.pass i) (feed_paths edit search q.geo d i)
    (congrFun ((hptr q.pass).symm.trans (hptr d)) i)

include d in
theorem feed_bound :
    (feeds d 0).length + (feeds d 1).length = (feeds d 2).length ∧
    (feeds d 2).length ≤ 74 * allowance f₁ := by
  have rows := d.result.weave.1.perm.length_eq
  rw [List.length_append] at rows
  have eq : (feeds d 0).length + (feeds d 1).length = (feeds d 2).length := by
    change (names d.result.sta).length + (names d.result.edit).length =
        (names (d.result.fresh.map Prod.snd)).length
    simp only [names,List.length_map] at rows ⊢
    exact rows.symm
  refine ⟨eq,?_⟩
  rw [←eq]
  change (names d.result.sta).length + (names d.result.edit).length ≤ _
  simp only [names,List.length_map]
  have len := d.result.normal.sta_change.length_eq
  have count := d.result.normal.edit_change.length_eq
  have short := d.result.count
  have bound := bands_le f₁
  unfold Traversal.allowance DisjointCoreBack.units
  omega

def basePrice := Ends.price + 24 + max (cost false) (cost true)

include d in
theorem Routed.time_le (edit : PerturbedEdit I K b p xs J G flip)
    (search : Bridge.Searches job events div) :
    q.time ≤ basePrice + 740 * allowance f₁ := by
  obtain ⟨eq,le⟩ := feed_bound d
  have upper (b : Bool) : cost b ≤ max (cost false) (cost true) := by
    cases b
    · exact le_max_left _ _
    exact le_max_right _ _
  have cap := upper b
  rw [Routed.time,q.same_feeds d edit search]
  unfold runCost Ends.steps basePrice
  omega

include d in
theorem Routed.headers (edit : PerturbedEdit I K b p xs J G flip)
    (search : Bridge.Searches job events div) :
    (sta q).length + (revised q).length ≤ 74 * allowance f₁ := by
  obtain ⟨eq,le⟩ := feed_bound d
  have cap := eq.trans_le le
  rw [←q.same_feeds d edit search] at cap
  change (names (sta q)).length + (names (revised q)).length ≤ _ at cap
  simpa only [names,List.length_map] using cap

theorem Routed.crossings :
    q.selected.items.length ≤ 2*xs.length+12 := by
  have len := congrArg List.length q.selected.batch.after_.originals.1
  rw [List.length_map] at len
  exact len.trans_le q.selected.batch.count

variable (c : Records q)

include d in
theorem Records.count_le (edit : PerturbedEdit I K b p xs J G flip)
    (search : Bridge.Searches job events div) :
    c.plan.count ≤ 86 * allowance f₁ := by
  have plain := q.headers d edit search
  have events := q.crossings
  have split (ps : List CrossingWire.Item) :
      (CrossingWire.sideSites ps false).length + (CrossingWire.sideSites ps true).length =
        ps.length := by
    unfold CrossingWire.sideSites
    simp only [List.length_map]
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      cases hp : p.site.polarity <;> simp [hp] at ih ⊢ <;> omega
  have same : c.plan.count =
      (sta q).length + (revised q).length + q.selected.items.length := by
    change (side q false).fresh.length + (side q true).fresh.length = _
    simp only [side,segment,List.length_append]
    have aux (b : Bool) (l e : List SiteData) : (plainSide b false l e).length + (plainSide b true l e).length = l.length + e.length := by
      cases b <;> simp [plainSide,add_comm]
    have eq : (plainSide b false (sta q) (revised q)).length +
        (plainSide b true (sta q) (revised q)).length =
          (sta q).length + (revised q).length := aux b _ _
    have sizes := split q.selected.items
    omega
  rw [same]
  unfold Traversal.allowance DisjointCoreBack.units at *
  omega

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish

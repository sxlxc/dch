module

public import DCH.Parametric.PublishedViews
public import DCH.Parametric.StageExchange
public import DCH.IntervalTree.MixedBudget
import Mathlib.Tactic

/-! Cost-domain proofs from the slot views and the actual changed
windows. The unchanged frame can include the two exterior runs of a
single repaired block as well as every untouched block in the epoch. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean
open scoped Classical
variable {V : Type} {E : ℕ→ℕ}

theorem window_legal {j} (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ) (s : Mutable V)
    (oldViews newViews : List (View (rankBudget j))) (pool : Finset ℕ)
    (stage : Stage (degree j) hp point tag s pool (payloads oldViews))
    (resident : s.Within ((covered oldViews).image tag)) (inj : Set.InjOn point pool)
    (order : separate oldViews) (nextOrder : separate newViews)
    (generic : PairSeparated (↑(covered oldViews) : Set Point))
    (few : (family oldViews).card≤blockCap j ∧ (family newViews).card≤blockCap j)
    (ad : Admits point tag pool oldViews) (ad' : Admits point tag pool newViews)
    (frame old born : List Payload) (prior : (payloads oldViews).Perm (frame++old))
    (now : (payloads newViews).Perm (frame++born)) :
    SecondaryCall.Legal hp point tag j s (.publish (reportHandles tag old) born) := by
  let pos : 0<rankBudget j := Nat.add_pos_left (by decide) _
  let bs := family oldViews
  let cs := family newViews
  let part := viewParts pos oldViews order
  let post := viewParts pos newViews nextOrder
  obtain ⟨A,sound,pub⟩ := stage.valid
  have tk : ∀ p ∈ bs.biUnion id,point (tag p)=p := by rw [family_cover]; exact ad.inverse
  have tk' : ∀ p ∈ cs.biUnion id,point (tag p)=p := by rw [family_cover]; exact ad'.inverse
  have published := activity_published pos order pub
  have repr := published_rep hp point tag bs part s sound (by rwa [family_cover]) tk stage.bounded published
  have clean := (perm_handles tag prior).nodup_iff.mp (frame_nodup order tag point ad.inverse)
  rw [handles_append] at clean
  refine .publish bs cs part post few sound repr (view_disjoint order) (by rwa [family_cover]) tk tk'
    stage.scope inj frame old born (pub.congr (fun _ => prior.mem_iff)) ?_ ?_ (fun _ m => clean.disjoint m) ?_ ?_
  · exact fun r m => ((view_catalog_pos pos oldViews order).choose_spec r).mp (prior.mem_iff.mpr m)
  · exact fun r m => ((view_catalog_pos pos newViews nextOrder).choose_spec r).mp (now.mem_iff.mpr m)
  · intro i m
    have both : i ∈ reportHandles tag (payloads oldViews) ↔ i ∈ reportHandles tag (frame++old) := (perm_handles tag prior).mem_iff
    rw [handles_append] at both
    obtain ⟨p,hp',eq⟩ := frame_member (both.mpr (List.mem_append_right _ m))
    obtain ⟨v,mv,mp⟩ := mem_covered.mp hp'
    exact eq ▸ (ad v mv p mp).2
  · intro r m a ma
    obtain ⟨v,mv,hit⟩ := List.mem_flatMap.mp (now.mem_iff.mpr (List.mem_append_right _ m))
    exact view_allow v tag pool (fun p mp => (ad' v mv p mp).2) r hit a ma

theorem exchange_legal {j} (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ) (s : Mutable V)
    (frame old born : List (View (rankBudget j))) (pool : Finset ℕ)
    (stage : Stage (degree j) hp point tag s pool (payloads (old++frame)))
    (resident : s.Within ((covered (old++frame)).image tag)) (inj : Set.InjOn point pool)
    (sep : separate (old++frame)) (nextSep : separate (born++frame))
    (generic : PairSeparated (↑(covered (old++frame)) : Set Point))
    (few : (family (old++frame)).card≤blockCap j ∧ (family (born++frame)).card≤blockCap j)
    (ad : Admits point tag pool (old++frame)) (ad' : Admits point tag pool (born++frame)) :
    SecondaryCall.Legal hp point tag j s (.publish (reportHandles tag (payloads old)) (payloads born)) := by
  have flip (vs : List (View (rankBudget j))) : (payloads (vs++frame)).Perm (payloads frame++payloads vs) := by
    unfold payloads; rw [List.flatMap_append]; exact List.perm_append_comm
  exact window_legal hp point tag s (old++frame) (born++frame) pool stage resident inj sep nextSep generic few ad ad'
    (payloads frame) (payloads old) (payloads born) (flip old) (flip born)

theorem discard_legal {j} (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ) (s : Mutable V)
    (vs : List (View (rankBudget j))) (pool : Finset ℕ) (i : ℕ) (stage : Stage (degree j) hp point tag s pool (payloads vs))
    (sep : separate vs) (few : (family vs).card≤blockCap j) (tk : ∀ p ∈ covered vs,point (tag p)=p) :
    SecondaryCall.Legal hp point tag j s (.erase i) := by
  let pos : 0<rankBudget j := Nat.add_pos_left (by decide) _
  obtain ⟨A,sound,pub⟩ := stage.valid
  exact .erase i (family vs) (viewParts pos vs sep) sound few (by rwa [family_cover])
    (fun a q m => (activity_published pos sep pub a q).mp m) stage.bounded

end DCH.Parametric.Outer.Catalog

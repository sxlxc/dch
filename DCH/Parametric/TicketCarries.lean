module

public import DCH.Parametric.InsertionWitness
public import DCH.Parametric.TicketTransaction
import Mathlib.Tactic

/-! Source support for every join in a public update. The erasure of
unused portions of the ticket dictionary does not affect the physical
state or any operation's running time. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean
open scoped Classical
variable {V : Type} {E : ℕ→ℕ} {point next : ℕ→Point} {tag tag' : Point→ℕ}

def AgreesOn (point next : ℕ→Point) (tag tag' : Point→ℕ) (S : Set Point) :=
  ∀ p∈S,tag p=tag' p ∧ point (tag p)=next (tag p)

theorem AgreesOn.weaken {S T} (same : AgreesOn point next tag tag' S) (sub : T⊆S) :
    AgreesOn point next tag tag' T := fun p m => same p (sub m)

theorem view_owns_arc {h} (v : View h) {r : Payload} (m : r∈v.payloads) {a : Arc} (ha : a∈r.arcs) : a.point∈v.lines :=
  upperVertices_subset _ (mem_upperChain.mp (view_arc v r m a ha))

theorem handles_congr (rs : List Payload) (same : ∀ r∈rs,∀ a∈r.arcs,tag a.point=tag' a.point) :
    reportHandles tag rs=reportHandles tag' rs := by
  apply List.flatMap_congr
  intro r m;apply List.map_congr_left;exact same r m

theorem CarryStages.relabel {σ rep h} {vs out : List (View h)} {bs : List (Birth (σ:=σ) rep)} {js : List Promotion}
    (st : CarryStages vs bs js out) {g : ℕ} (arity : 2≤g) (hp : VerticalHeap V E) (s : Mutable V)
    (pool : Finset ℕ) (inj : Set.InjOn point pool) (dec : ∀ i∈pool,point i=next i)
    (same : ∀ p∈covered vs,tag p=tag' p) (sep : separate vs) (ad : Admits point tag pool vs)
    (stage : Stage g hp point tag s pool (payloads vs)) :
    publishAll hp point tag g s js=publishAll hp next tag' g s js := by
  induction st generalizing s with
  | stop => rfl
  | @join birth z births js out old frame fresh live eq selected output rank previous issued tail ih =>
    have sep' := merged_separate old frame fresh sep eq
    have ad' := merged_admits old frame fresh ad eq
    have all_ := merged_covered old frame fresh eq
    have same' : ∀ p∈covered (fresh::frame),tag p=tag' p := all_ ▸ same
    have ids (f : Point→ℕ) : retiredHandles f z=reportHandles f (payloads old) := by
      rw [retiredHandles,previous,List.flatMap_map];exact view_tickets f old
    have sameIds : retiredHandles tag z=retiredHandles tag' z := by
      rw [ids,ids];apply handles_congr;intro r m a ma
      obtain ⟨v,hv,hr⟩ := List.mem_flatMap.mp m
      exact same _ (mem_covered.mpr ⟨v,List.mem_append_left _ hv,view_owns_arc v hr ma⟩)
    have born : reports none none z.issued.born=fresh.payloads := by rw [issued];rfl
    obtain ⟨A,valid,pub⟩ := stage.valid
    have tx : transact hp point tag g s (retiredHandles tag z) (reports none none z.issued.born)=
        transact hp next tag' g s (retiredHandles tag' z) (reports none none z.issued.born) := by
      rw [←sameIds,ids,born];apply transact_congr arity hp s valid pool stage.scope inj dec
      · exact ids_in_pool (ad.part (fun v hv => List.mem_append_left _ hv))
      · intro r hr a ha;exact same' _ (mem_covered.mpr ⟨_,List.mem_cons_self,view_owns_arc fresh hr ha⟩)
      · exact view_allow fresh tag pool (fun p m => (ad' fresh List.mem_cons_self p m).2)
      · exact fun r hr => ⟨_,view_good fresh r hr⟩
    have one : promotion g hp point tag s z=promotion g hp next tag' s z := by
      simp only [reports] at tx
      simp only [promotion]
      rw [tx,sameIds]
    let mid := (promotion g hp point tag s z).ret
    have post : Stage g hp point tag mid pool (payloads (fresh::frame)) := by
      change Stage g hp point tag (transact hp point tag g s (retiredHandles tag z) (reports none none z.issued.born)).ret _ _
      rw [ids,born]
      have ex := stage_exchange arity hp point tag s pool inj frame old [fresh] stage sep sep' ad ad'
      rwa [show payloads [fresh]=fresh.payloads from List.append_nil _] at ex
    have rest := ih mid same' sep' ad' post
    dsimp only [mid] at rest
    simp only [publishAll,←one,rest]

end DCH.Parametric.Outer.Catalog

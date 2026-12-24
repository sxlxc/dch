module

public import DCH.Hull.ChartEpochTicketEpochPrice
import Mathlib.Tactic

/-! Stability of physical transfer tests and intermediate states under extending the issued tickets. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}

open Buckets (Config)
open Buckets.Stream (inserted schedule removed)
open Maintenance Perturb Filter
open Sentinels.Symbolic (Report editReal retired powers)
namespace Terminal

variable {c : Config} {idx : Buckets.Epoch} {cs : List SCall} {cmd : SCall}
  {ids : List ℕ} {rs : List Sentinels.Symbolic.Report}
  {v : ℝ → Point → Point} {getId : ℝ → Point → ℕ}

local notation "base" => baseHeap.toVerticalHeap

open Sentinels.Symbolic.Support
open Buckets
variable {d : Config} {S : Set Point} {L : Set ℕ}


structure Extension (S : Set Point) (L : Set ℕ) (c d : Config) : Prop where
  height : c.exponent=d.exponent
  tags : ∀ p∈S,c.tag p=d.tag p ∧ c.tag p∈L
  decoder : ∀ i∈L,c.point i=d.point i

theorem Extension.ex (agree : Extension S L c d) :
    ∀p∈S,powers c.tag p=powers d.tag p := by
  intro p mem
  simp only [powers,(agree.tags p mem).1]

theorem Extension.test (agree : Extension S L c d) (ok : mutable S L idx)
    (i : ℕ) (req : Request) (scope : ∀t∈req,target S t) :
    Write.forced c idx i req=Write.forced d idx i req := by
  cases req with
  | none => rfl
  | some t =>
    obtain ⟨lo,hi⟩ := (scope t rfl).2.2
    cases own : idx.db.links.actual.owner i with
    | none => simp only [Write.forced,Buckets.packet,Option.map_some,effect,own,decideChange,Write.failure]
    | some u =>
      have ⟨l,r⟩ := ok.1.2 u
      have eq : (idx.tree.extents u).fits (powers c.tag) t.placement.lo t.placement.hi=
          (idx.tree.extents u).fits (powers d.tag) t.placement.lo t.placement.hi := by
        simp only [Sentinels.Symbolic.Site.fits,
          compare_eq agree.ex (a:=.key t.placement.lo.atom) (b:=.key (idx.tree.extents u).lo.atom)
            (leaf_atom lo) (leaf_atom l),
          compare_eq agree.ex (a:=.key (idx.tree.extents u).hi.atom) (b:=.key t.placement.hi.atom)
            (leaf_atom r) (leaf_atom hi)]
      simp only [Write.forced,Buckets.packet,Option.map_some,effect,own,decideChange,fits,
        Sentinels.Symbolic.RecordKeys.Placement.named,Sentinels.Symbolic.RecordKeys.Site.fits_named,eq]

def scopedEdits (S : Set Point) (L : Set ℕ) (xs : Batch.Edits) :=
  ∀e∈xs,e.1∈L ∧ ∀t∈e.2,target S t

private theorem output_step (c : Config) (idx : Buckets.Epoch) (i : ℕ) (t : Request)
    (xs : Batch.Edits) :
    Batch.result c idx ((i,t)::xs)=Batch.result c (Write.result c idx i t) xs := rfl

private def recordFailure (i : ℕ) (test : Bool) (tail : List ℕ) :=
  if test then i::tail else tail

private theorem failure_step (c : Config) (idx : Buckets.Epoch) (i : ℕ) (t : Request)
    (xs : Batch.Edits) :
    Batch.failures c idx ((i,t)::xs)=recordFailure i (Write.forced c idx i t)
      (Batch.failures c (Write.result c idx i t) xs) := rfl

theorem Extension.line_eq (agree : Extension S L c d) (ok : mutable S L idx)
    (i : ℕ) (hit : i∈L) (t : Request) (sub : ∀ y∈t,target S y) :
    Write.result c idx i t=Write.result d idx i t ∧ mutable S L (Write.result c idx i t) := by
  have step := write_eq base agree.ex agree.decoder idx ok i hit t sub
  exact ⟨congrArg (fun v => v.ret.data) step.1,step.2⟩

/-- Keep the recursion abstract over the scan functions. This permits checking the
induction without unfolding the base heap inside a dependent elimination. -/
private theorem replayRows (S : Set Point) (L : Set ℕ)
    (step : Config → Buckets.Epoch → ℕ → Request → Buckets.Epoch)
    (out : Config → Buckets.Epoch → Batch.Edits → Buckets.Epoch)
    (track : Config → Buckets.Epoch → Batch.Edits → List ℕ)
    (first : ∀a m,out a m []=m)
    (start : ∀a m,track a m []=[])
    (output_step : ∀a m i t xs,out a m ((i,t)::xs)=out a (step a m i t) xs)
    (failure_step : ∀a m i t xs,track a m ((i,t)::xs)=recordFailure i (Write.forced a m i t)
        (track a (step a m i t) xs))
    (agree : Extension S L c d)
    (move : ∀m,mutable S L m → ∀i∈L,∀t,(∀ y∈t,target S y) →
      step c m i t=step d m i t ∧ mutable S L (step c m i t))
    (ok : mutable S L idx) (xs : Batch.Edits) (scope : scopedEdits S L xs) :
    track c idx xs=track d idx xs ∧ out c idx xs=out d idx xs ∧ mutable S L (out c idx xs) := by
  induction xs generalizing idx with
  | nil => rw [first,first,start,start];exact ⟨rfl,rfl,ok⟩
  | cons x xs ih =>
    obtain ⟨i,t⟩ := x
    have ⟨hit,sub⟩ := scope (i,t) List.mem_cons_self
    have next := move idx ok i hit t sub
    have eq := next.1
    have more := next.2
    obtain ⟨tail,last,closed⟩ := ih (idx:=step c idx i t) more
      (fun x hx => scope x (.tail _ hx))
    have stepRows := last.trans (congrArg (fun m => out d m xs) eq)
    have stepFailures := tail.trans (congrArg (fun m => track d m xs) eq)
    have stepRecord := congrArg₂ (recordFailure i) (agree.test ok i t sub) stepFailures
    exact ⟨(failure_step c idx i t xs).trans (stepRecord.trans (failure_step d idx i t xs).symm),
      (output_step c idx i t xs).trans (stepRows.trans (output_step d idx i t xs).symm),
      Eq.mpr (congrArg (mutable S L) (output_step c idx i t xs)) closed⟩

theorem Extension.rows (agree : Extension S L c d) (ok : mutable S L idx)
    (xs : Batch.Edits) (scope : scopedEdits S L xs) :
    Batch.failures c idx xs=Batch.failures d idx xs ∧
    Batch.result c idx xs=Batch.result d idx xs ∧ mutable S L (Batch.result c idx xs) := by
  exact replayRows S L Write.result Batch.result Batch.failures (fun _ _ => rfl)
    (fun _ _ => rfl) output_step failure_step agree (fun _ h i hi t ht => agree.line_eq h i hi t ht)
    ok xs scope

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller

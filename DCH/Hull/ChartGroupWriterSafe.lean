module

public import DCH.Hull.ChartGroupWriterMaterialize
import Mathlib.Tactic

/-! Every vertex in a bulk publication is still live. In particular the two ordered hulls of a carry draw their endpoints from the same registry. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
open PointerMachine HeapFrame Parametric Kinetic IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Slot.Primary (Reg Work Program)
open BucketMemory.Native.Historical (Preserves SideAt)
open Sentinels.Symbolic.RecordKeys (Row Key)
open Buckets (Config PairAt)
open scoped Classical

variable {m k frame z : Rows 6} {s t u : Work} {d : JoinDelete.Physical.Directory}
  {H : Rows 9} {mate : ℕ → ℕ} {i j a b : ℕ} {v : Fin 6 → Word} {c : Config} {fb : Row}
  {p r : Point} {ps xs ys : List Point} {w w' : Word} {ids : List ℕ} {xs' : List ℕ}

open Outer Catalog Kinetic.Tournament
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D}
  {S : Finset Point} {h : ℕ} {tab : Slot.Table h} {js : List ℕ}
  {cache : Cache (Block rep) h} {rs : List (Route h)} {seed out : Block rep}
  {event : Birth rep} {events : List (Birth rep)} {ch : Native.Change} {changes : List Native.Change}

structure Safe (S : Finset Point) (ch : Native.Change) : Prop where
  order : Increasing ch.2
  old : ∀p∈ch.1,p∈S
  new_ : ∀p∈ch.2,p∈S

theorem visit_safe (v : Visit hs m tab cache j a ids seed event rs)
    (first : seed.lines⊆S) (rest : ∀r∈rs,(cache.get r).lines⊆S) :
    event.output.lines⊆S ∧ Safe S (Native.changeOf event) := by
  have each : ∀x∈event.inputs,x.lines⊆S := by
    rw [v.inputs]
    intro x hx
    rcases List.mem_cons.mp hx with rfl|m
    · exact first
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp m
    exact rest r mem
  have included : event.output.lines⊆S := by
    intro p hp
    rw [v.valid.2.2.2.2,Finset.mem_biUnion] at hp
    obtain ⟨s,sel,mem⟩ := hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp sel)
    exact each x hx mem
  refine ⟨included,?_,?_,?_⟩
  · change Increasing event.chain
    rw [v.valid.2.2.2.1];exact upperChain_increasing _
  · intro p hp
    change p∈event.retired.flatten at hp
    rw [v.valid.2.2.1] at hp
    obtain ⟨ps,hps,pt⟩ := List.mem_flatten.mp hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hps
    exact each x hx (upperVertices_subset _ (mem_upperChain.mp pt))
  · intro p hp
    change p∈event.chain at hp
    rw [v.valid.2.2.2.1] at hp
    exact included (upperVertices_subset _ (mem_upperChain.mp hp))

theorem stages_safe (st : Stages hs m tab cache j ids seed events out js rs)
    (first : seed.lines⊆S) (rest : ∀r∈rs,(cache.get r).lines⊆S) :
    ∀e∈events,Safe S (Native.changeOf e) := by
  induction st with
  | stop => simp
  | more visit_ _ ih =>
    obtain ⟨live,ok⟩ := visit_safe visit_ first (fun _ hit => rest _ (List.mem_append_left _ hit))
    intro e he
    rcases List.mem_cons.mp he with rfl|hit
    · exact ok
    · exact ih live (fun _ m => rest _ (List.mem_append_right _ m)) _ hit

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer

module

public import DCH.Hull.ChartGroupNativeBuild
import Mathlib.Tactic

/-! Project an arbitrary native heap to the fields read by the rank
scheduler. The extra fields are empty exactly where needed to run
the growing preparation routine. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical


open Slot.Primary (Root Present)
open Merger.Physical (Extends)
open JoinDelete.Physical.JoinFork (twoLevels)
open Outer (Block)
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J L : Rows 9} {a b i : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {x y root : Cell} {xs ys zs : List Cell} {l r out : Block rep} {bs : List (Block rep)}

variable {m k : Rows 6} {e : RecordFields.Extra 3}
  {s : Group.Mem} {p : Slot.Payload}

open Kinetic.Tournament
variable {h j : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}

def low (r : Fin 9 → Word) := fun i : Fin 6 => r (Fin.castAdd 3 i)
def high (r : Fin 9 → Word) := fun i : Fin 3 => r (Fin.natAdd 6 i)

def project (H : Rows 9) : Rows 6 :=
  Finmap.keysLookupEquiv.symm ⟨⟨H.keys,fun i => (H.lookup i).map low⟩,
    fun i => by simp [Finmap.lookup_isSome,Finmap.mem_keys]⟩

def extra (H : Rows 9) : RecordFields.Extra 3 :=
  fun i => ((H.lookup i).map high).getD (fun _ => .nil)

@[simp] theorem project_keys (H : Rows 9) : (project H).keys=H.keys := by simp [project]
@[simp] theorem project_lookup (H : Rows 9) (i : ℕ) :
    (project H).lookup i=(H.lookup i).map low := by simp [project]

theorem support (H : Rows 9) : RecordFields.Supported (extra H) (project H) := by
  intro i off
  rw [project_keys] at off
  simp [extra,Finmap.lookup_eq_none.mpr (show i∉H from off)]

theorem recover (H : Rows 9) : RecordFields.heap (extra H) (project H)=H := by
  apply Finmap.ext_lookup;intro i
  rw [RecordFields.lookup,project_lookup]
  cases hit : H.lookup i with
  | none => rfl
  | some row =>
    simp only [extra,hit,Option.map_some,Option.getD_some,Option.some.injEq]
    funext i
    exact Fin.addCases (fun _ => RecordFields.first ..) (fun _ => RecordFields.last ..) i

def Over (m : Rows 6) (H : Rows 9) := ∀i∈m,(project H).lookup i=m.lookup i

theorem Over.more (old : Over m H) (ext : Extends H J) : Over m J := by
  intro i hi
  have rd := old _ hi
  obtain ⟨v,hit⟩ := Finmap.mem_iff.mp hi
  rw [project_lookup,hit] at rd
  obtain ⟨row,read_,data⟩ := Option.map_eq_some_iff.mp rd
  rw [project_lookup,ext _ _ read_,hit]
  exact congrArg some data

theorem Live.more (old : Live d H p l) (ext : Extends H J) : Live d J p l := by
  obtain ⟨present,⟨q⟩⟩ := old
  exact ⟨present,⟨q.move ext (fun _ _ => rfl)⟩⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native

module

public import DCH.JoinDelete.ExtractorMixed
import Mathlib.Tactic

/-! Every visible point of the newly rebuilt extractor is on its
right input. Deleting one therefore supplies an empty replacement
packet. No guard on the number or origin of the new vertices is needed. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open SharedHandle.Alignment (Item locate addresses)
open ExtractorMove (Mem)
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}

namespace Paper
open Merger.Physical.PaperReplace.Direct.Symbolic
open Online.Search (meter)
local notation "credit_" => (Handle.potential (Uniform.potential meter))
local notation "rate_" => (Uniform.rate meter+412)
local notation "engine_" => (Uniform.ops meter)
local notation "after_" => I.replace d p L
local notation "news_" => I.report (I.replace d p L)

variable {s : Cache} {v : Core} {raw : LocatorTable} {g : Point → ℕ}

open ForkPath.Borrowed ForkPath.Borrowed.Compact
open ExtractorMove (Local)
open Merger.Physical.BridgeCode (exclusive)
variable {dir l r : ℕ} {D : Physical.Directory} {A B : List Cell}
  {u t : Local} {start : Point → ℕ} {es : List Item} {h : Storage}


local notation "billed_" => (Uniform.rate meter+412+437)

namespace Refresh

structure Fresh (D : Physical.Directory) (h : Storage) (dir : ℕ) (s : Cache)
    (I : Inputs) (loc : LocatorTable) : Prop where
  paired : Paired D dir h s I loc
  reserve : Handle.firstPass I≤s.reserve
  disjoint : exclusive I
  right : I.visible=I.right

theorem disjoint_sources {S T : Finset Point} (d : Bool) (sep : Disjoint S T) :
    exclusive (inputsAt d S T) := by
  have subset (U : Finset Point) : (UpperChain U).toFinset⊆U :=
    fun _ h => upperVertices_subset _ (mem_upperChain.mp (List.mem_toFinset.mp h))
  have both := sep.mono (subset S) (subset T)
  cases d
  · exact both
  · exact both.symm

theorem Fresh.legal (initial : Fresh D h dir s I loc) (vis : p∈I.visible) :
    LegalReplace I true p [] ∧ p∉I.side false ∧ exclusive (I.replace true p []) := by
  obtain ⟨_,l,r,A,B,res⟩ := initial.paired
  obtain ⟨_,_,ready,_⟩ := res.1.expose
  let S := I.right.toFinset
  let T := I.left.toFinset
  have eq : inputsAt true S T=I := by simp [S,T,inputsAt,←ready.legal.1,←ready.legal.2]
  have hp : p∈S := List.mem_toFinset.mpr (initial.right ▸ vis)
  have hit : p∈UpperChain (S∪T) := by rw [←inputsAt_visible true,eq];exact vis
  have del : Removal (fun _ => true) S (S.erase p) p :=
    ⟨Finset.erase_subset ..,by simp,fun q h ne _ => Finset.mem_erase.mpr ⟨ne,h⟩⟩
  have empty : newlyVisible S (S.erase p)=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro q hq yes
    apply of_decide_eq_true yes
    rw [←show I.right=UpperChain S from ready.legal.2]
    exact List.mem_toFinset.mp (del.subset (upperVertices_subset _ (mem_upperChain.mp hq)))
  obtain ⟨legal,update⟩ := del.legal_call true hit hp
  rw [empty,eq] at legal update
  rw [update]
  exact ⟨legal,fun mem => Finset.disjoint_left.mp initial.disjoint (List.mem_toFinset.mpr mem) hp,
    disjoint_sources true (initial.disjoint.symm.mono_left del.subset)⟩

theorem Fresh.remove (initial : Fresh D u.heap dir s I loc) (vis : p∈I.visible)
    (arg : u.reg 0=.ptr (loc.locate p)) (root : u.reg 9=.ptr dir) (nil : u.reg 1=.nil) :
    ∃t ans next,Response Zig.algorithm D dir u t s I loc true p [] ans next := by
  obtain ⟨edit,away,dis⟩ := initial.legal vis
  obtain ⟨ok,l,r,A,B,before⟩ := initial.paired
  exact mixed ok before arg root ⟨[],nil,trivial,rfl,by simp⟩ edit away dis (by simp) initial.reserve

end Refresh

end Paper

end DCH.JoinDelete.Physical.ExtractorGate

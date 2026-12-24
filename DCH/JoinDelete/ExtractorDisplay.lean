module

public import DCH.JoinDelete.ExtractorLeafFrame
public import DCH.JoinDelete.ExtractorRaw
import Mathlib.Tactic

/-! The caller rows needed during publication can be described before the leaf splice. Only the pointer to the retired occurrence is cleared on these rows. -/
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
open SharedHandle.Creation

variable {live : Point → Bool} {pre post : List Cell} {pivot : Cell} {root : ℕ}
  {m n : Mem} {c sibling : Node Cache} {time units : ℕ} {left right : PhysicalStep Cache}
  {childNode below cap : ℕ} {tag : Word} {Q : Bool → Routine 16 9}
  {S T : Finset Point} {k : Storage}

structure Display (D : Physical.Directory) (live : Point → Bool) (root : ℕ)
    (pre post : List Cell) (pivot : Cell) (S T : Finset Point) (z : Storage) : Prop where
  thread : Thread z root (pre++pivot::post)
  owner : FingerTree.Code.read z pivot.addr 2=some (.ptr root)
  base : pivot.base=D.base pivot.point
  count : FingerTree.Code.read z root 2=some (.scalar (pre.length+post.length+1 : ℕ))
  records : ∀q∈S∪T,q∉vertexFinset (S∪T) →
    FingerTree.Code.read z (D.base q) 3=some (flag (D.base q) (!live q)) ∧
    ∃slots,LocatorStack.Stack z (D.base q) slots ∧ pivot.addr∉D.base q::slots ∧ root∉D.base q::slots

variable {z : Storage} {out : List Cell} {owner : ℕ} {y : Cell}

theorem Display.detached (a : Display D live root pre post pivot S T z) :
    LevelFrame (setField z pivot.addr 5 .nil) D live ((S∪T) \ vertexFinset (S∪T)).toList
      root pre post pivot := by
  obtain ⟨row,lk,_⟩ := fetch a.owner
  have present : pivot.addr∈z.keys := Finmap.mem_of_lookup_eq_some lk
  have fr : Preserves z (setField z pivot.addr 5 .nil) 5 := by
    simpa [setField,lk] using (Preserves.edit lk (5 : Fin 9) .nil)
  refine ⟨⟨a.thread.forward.copy (fun i _ => fr.2 i 1 (by decide)),
    a.thread.backward.copy (fun i _ => fr.2 i 8 (by decide)),a.thread.unique,
    fr.chain (by decide) (by decide) (by decide) a.thread.cells⟩,
    (fr.2 _ 2 (by decide)).trans a.owner,a.base,by rw [set_read present];simp,
    (fr.2 _ 2 (by decide)).trans a.count,?_,?_⟩
  · intro q hq
    obtain ⟨mem,no⟩ := Finset.mem_sdiff.mp (Finset.mem_toList.mp hq)
    obtain ⟨_,slots,stack,ne,_⟩ := a.records q mem no
    refine ⟨slots,stack.transport ?_⟩
    intro i hi f
    have diff : i≠pivot.addr := fun eq => ne (eq ▸ hi)
    simp [set_read present,diff]
  · intro q hq
    obtain ⟨mem,no⟩ := Finset.mem_sdiff.mp (Finset.mem_toList.mp hq)
    exact (fr.2 _ 3 (by decide)).trans (a.records q mem no).1

theorem retained_display
    (data : Display D live root pre post pivot S T z)
    (ext : Extends z h) (own : ∀i∈z.keys,i∉owner::out.map Cell.addr)
    (old : y∈out)
    (keep : ∀i∉owner::out.map Cell.addr,∀f,FingerTree.Code.read k i f=FingerTree.Code.read h i f) :
    Extends (setField z pivot.addr 5 .nil) (unwound k pivot.addr y.addr) := by
  obtain ⟨r,lk,_⟩ := fetch data.owner
  have stay (i) (hi : i∈z.keys) (f) : FingerTree.Code.read k i f=FingerTree.Code.read z i f := by
    obtain ⟨row,found⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp hi))
    rw [keep _ (own _ hi)]
    simp [FingerTree.Code.read,found,ext i _ found]
  have atK : pivot.addr∈k.keys := Finmap.mem_of_lookup_eq_some
    (fetch ((stay _ (Finmap.mem_of_lookup_eq_some lk) _).trans data.owner)).choose_spec.1
  intro i row read_
  have mem : i∈(setField z pivot.addr 5 .nil).keys := Finmap.mem_of_lookup_eq_some read_
  rw [set_keys] at mem
  have no : i≠y.addr := fun eq => own _ mem (eq ▸ List.mem_cons_of_mem _ (List.mem_map_of_mem old))
  rw [unwound,Finmap.lookup_erase_ne no,←read_]
  apply lookup_congr
  intro f
  rw [set_read atK,set_read (show pivot.addr∈z.keys from Finmap.mem_of_lookup_eq_some lk),stay _ mem]

theorem Display.off_root (a : Display D live root pre post pivot S T z) :
    ∀q∈(S∪T) \ vertexFinset (S∪T),∃slots,
      LocatorStack.Stack (setField z pivot.addr 5 .nil) (D.base q) slots ∧ root∉D.base q::slots := by
  intro q hq
  obtain ⟨mem,no⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨_,slots,stack,ne,ex⟩ := a.records q mem no
  have present := Finmap.mem_of_lookup_eq_some (fetch a.owner).choose_spec.1
  refine ⟨slots,stack.transport ?_,ex⟩
  intro i hi f
  have diff : i≠pivot.addr := fun eq => ne (eq ▸ hi)
  simp [set_read present,diff]

end Refresh

end Paper

end DCH.JoinDelete.Physical.ExtractorGate

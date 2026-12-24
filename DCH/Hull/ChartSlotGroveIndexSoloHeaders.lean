module

public import DCH.Hull.ChartSlotGroveIndexSoloSeparate
import Mathlib.Tactic

/-! The terminal cut writes a leaf, a coordinate record and occurrence backlinks. All three public headers survive unchanged. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
open PointerMachine HeapFrame JoinDelete
open Merger.Physical (Cell)
open Merger.Physical.SharedHandle.Alignment (Item locate locate_mem addresses)
open Merger.Physical.SharedHandle.Creation (headers cells)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read)
open scoped Classical

variable {H K J : Rows 9} {i j n : ℕ} {x y : Cell} {e : Item} {p : Point}
variable {q : Model}

namespace Join
open Wire (Mounted)
variable {d : JoinDelete.Physical.Directory} {S T : Finset Point} {A B : List Cell}
  {l r child leaf root : ℕ} {side : Bool} {a : Descent.Machine}
  {fork : Mounted H K d S T A B l r child leaf root}
  (issued : Wire.Issued fork x p side J a)
  (outside : p∉(ite (side=true) S T))
variable {G M : Rows 9} {t u : Descent.Machine} {pre post xs : List Cell}
  {res : Replaced fork x p side outside J a G t}
open Merger.Physical.SharedHandle.Retained (read_live)
variable {b : Descent.Machine} {U V W : Rows 9} {P Q L R : List Cell}
  {z : Cell} {zs : List Upper.Promotion} {ok : Resident outside res pre post xs y u M}



open JoinDelete.Physical
open Grove.Prepare.Operand.Index (Indexed)
local notation "q_" => (model res.issued outside)
local notation "lc_" => fork.fork.lowerCache
local notation "uc_" => fork.fork.upperCache
local notation "all_" => (ite (side=true) S T)
local notation "left_" => (S.erase p)
local notation "right_" => (T.erase p)
local notation "below_" => (pre++xs++post)
local notation "above_" => (P++Upper.above zs++Q)
local notation "priv_" => (L++Upper.aside zs++R)
local notation "bot_" => (ite (side=true) A [])
local notation "peer_" => (ite (side=true) [] B)

variable (snd : Second outside ok b U V W P Q L R z zs)
    (src : Children H d S T l r A B)
    (single : (if side=true then T else S)={p}) (pt : x.point=p)

open Merger.Physical.SharedHandle.Creation (lookup_of_fields)

theorem node_count (fork : Mounted H K d S T A B l r child leaf root)
    (hi : i∈[root,child,leaf]) : ∃a : ℕ,Wire.word K i 2=some (.scalar a) := by
  rcases List.mem_cons.mp hi with rfl|rest
  · exact ⟨fork.fork.upper.length,Option.map_eq_some_iff.mpr ⟨_,fork.parent.data,rfl⟩⟩
  rcases List.mem_cons.mp rest with rfl|rest
  · exact ⟨fork.fork.lower.length,Option.map_eq_some_iff.mpr ⟨_,fork.lowerLevel.data,rfl⟩⟩
  obtain rfl := List.mem_singleton.mp rest
  exact ⟨0,by simpa using fork.extractor.count⟩

theorem node_off (index : Grove.Prepare.Operand.Index.Indexed fork)
    (hi : i∈[root,child,leaf]) :
    i∉fork.fork.lowerCache.rows ∧ i∉fork.fork.upperCache.rows := by
  obtain ⟨a,count⟩ := node_count fork hi
  exact ⟨Patch.private_count fork.lower_ready count (fun eq =>
    by cases Option.some.inj (count.symm.trans (eq.symm ▸ index.lower_empty))),
    Patch.private_count fork.upper_ready count (fun eq =>
      by cases Option.some.inj (count.symm.trans (eq.symm ▸ index.upper_empty)))⟩

theorem node_arity (fork : Mounted H K d S T A B l r child leaf root)
    (hi : i∈[root,child,leaf]) :
    (∀a,Wire.word K i 0≠some (.scalar a)) ∧
      (Wire.word K i 0=some .nil → Wire.word K i 2=some (.scalar 0)) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl
  · simp [Wire.word,FingerTree.Code.read,fork.parent.data,JoinLevel.header]
  · simp [Wire.word,FingerTree.Code.read,fork.lowerLevel.data,JoinLevel.header]
  simp [Wire.word,FingerTree.Code.read,fork.extractor.header,JoinFork.emptyRow,JoinLevel.blank]

theorem node_cut (sent : Descent.Sent d p K J root x.addr 2 a)
    (fork : Mounted H K d S T A B l r child leaf root)
    (hi : i∈[root,child,leaf]) (f : Fin 9) :
    FingerTree.Code.read J i f=FingerTree.Code.read K i f := by
  obtain ⟨a,count⟩ := node_count fork hi
  obtain ⟨off,zero⟩ := node_arity fork hi
  obtain ⟨N,b,last,_,change,installed,out,_⟩ := sent.result
  have unchanged : N.lookup i=K.lookup i := by
    rcases change.off i with h|⟨_,_,_,_,path⟩
    · exact h
    cases Option.some.inj (count.symm.trans path.origin.1.level)
  have same (f) : FingerTree.Code.read N i f=FingerTree.Code.read K i f := by
    rw [FingerTree.Code.read,unchanged];rfl
  have terminal := installed.bottom
  have st := Descent.Vertical.bottom terminal
  have first : i≠d.base p := by
    intro eq
    obtain ⟨a,rd⟩ := terminal.origin.1.baseRow
    apply off a
    rw [Wire.word,←same,eq];exact rd
  have second : i≠b := by
    intro eq
    subst b
    have nil_ := zero ((same _).symm.trans st.empty)
    have bad := Option.some.inj (nil_.symm.trans ((same _).symm.trans out.initial))
    norm_num at bad
  have third : i≠last := by
    intro eq
    subst last
    cases Option.some.inj (count.symm.trans ((same _).symm.trans terminal.origin.1.level))
  rw [out.cut.outside _ (by simp [first,second,third]) f]
  exact same _

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit

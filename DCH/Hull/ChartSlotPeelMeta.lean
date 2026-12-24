module

public import DCH.Hull.ChartSlotPeelSplit
import Mathlib.Tactic

/-! A locator write on a coordinate row preserves the entire balanced merger forest. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
open PointerMachine HeapFrame Parametric Kinetic
open Outer (Block)
open JoinDelete.Physical
open Merger.Physical (Cell head Extends Base)
open Merger.Physical.SourceSplice (Thread Extends.read Chain.hasPayload)
open Merger.Physical.SharedHandle.Retained (read_live)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Fragment Program)
open Lift (Kept)
open Upward (roundPacket Shipment prepaid)
open Cleanup (Bill Issued History)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K : Rows 9} {i j node n : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {ranks : Finset ℕ}
  {A B X Y P Q R : List Cell} {S T L : Finset Point} {p : Point} {x y z : Cell}
  {s t u : Machine} {m k frame : Rows 6} {mate next : ℕ → ℕ}

variable {xs : List (Finset Point)} {work : ℕ}

open Prepare Prepare.Operand.Index
open JoinDelete.Physical.JoinFork (extends_mem)
open Merger.Physical.SharedHandle.Creation (lookup_of_fields)
variable {G : Rows 9} {pool : Finset ℕ} {child leaf root : ℕ}
  {q : Wire.Mounted H J d S T A B i j child leaf root}

structure Meta (G K : Rows 9) : Prop where
  keys : G.keys⊆K.keys
  point : ∀x,Base G x → Base K x
  same : ∀i∈G.keys,(∀x : Cell,x.base=i → ¬Base G x) → K.lookup i=G.lookup i

theorem Meta.restrict (out : Meta G K) (sub : Extends H G) : Meta H (slice G H K) := by
  have keep (i) (hi : i∈H.keys) : i∈(slice G H K).keys :=
    slice_keys.mpr ⟨out.keys (extends_mem sub hi),.inl (fun _ => hi)⟩
  refine ⟨keep,?_,?_⟩
  · intro x hx
    obtain ⟨v,h,a,b⟩ := hx
    exact slice_coords _ _ (out.point x ⟨_,sub _ _ h,a,b⟩)
  intro i hi no
  obtain ⟨r,rd⟩ := Finmap.mem_iff.mp hi
  rw [slice_inside (keep i hi),out.same _ (extends_mem sub hi) ?_,sub _ _ rd,rd]
  intro x eq base
  subst i
  obtain ⟨v,h,a,b⟩ := base
  have e := Option.some.inj ((sub _ _ rd).symm.trans h)
  subst v
  exact no _ rfl ⟨_,rd,a,b⟩

theorem neq_base {f : Fin 9} (small : f=0 ∨ f=1)
    (edge : ∀a,FingerTree.Code.read H i f≠some (.scalar a)) :
    ∀x : Cell,x.base=i → ¬Base H x := by
  rintro x rfl ⟨v,rd,a,b⟩
  rcases small with rfl|rfl
  · exact edge _ (Option.map_eq_some_iff.mpr ⟨_,rd,a⟩)
  exact edge _ (Option.map_eq_some_iff.mpr ⟨_,rd,b⟩)

theorem Meta.clean (out : Meta H K) : Clear H K S := by
  refine ⟨?_,out.point⟩
  intro p _ i tag f _
  have away : ∀x : Cell,x.base=i → ¬Base H x := by
    rcases tag with ⟨_,link,_⟩|⟨_,_,link,_⟩
    · exact neq_base (.inl rfl) (address_of_ptr link)
    exact neq_base (.inr rfl) (fun _ h => by cases Option.some.inj (h.symm.trans link))
  rw [Wire.word,FingerTree.Code.read,out.same _ tag.live away];rfl

theorem Meta.thread (out : Meta H K) (live : At d H S node X) :
    Thread K node X ∧ FingerTree.Code.read K node 2=some (.scalar X.length) := by
  have addr (i) (hi : i∈node::X.map Cell.addr) : K.lookup i=H.lookup i := by
    rcases List.mem_cons.mp hi with rfl|hx
    · refine out.same _ (read_live live.count) (neq_base (.inr rfl) ?_)
      intro a h
      have ne := Option.some.inj (h.symm.trans (Wire.thread_head live.thread))
      cases X <;> cases ne

    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hx
    have link := (Chain.hasPayload live.thread.cells mem).1
    exact out.same _ (read_live link) (neq_base (.inl rfl) (address_of_ptr link))
  have eq (i) (hi : i∈node::X.map Cell.addr) (f : Fin 9) :
      Wire.word K i f=Wire.word H i f := by
    rw [Wire.word,FingerTree.Code.read,addr _ hi];rfl
  have fw := live.thread.forward.copy (k:=K) (fun i hi => eq _ hi 1)
  refine ⟨⟨fw,live.thread.backward.copy ?_,live.thread.unique,
    Merger.Physical.SourceSplice.build_chain _ fw.2 ?_⟩,
    (eq _ List.mem_cons_self 2).trans live.count⟩
  · intro i hi;exact eq _ (by simpa using hi) 8
  intro x hx
  obtain ⟨link,base⟩ := Chain.hasPayload live.thread.cells hx
  exact ⟨(eq _ (.tail _ (List.mem_map_of_mem hx)) 0).trans link,out.point _ base⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling

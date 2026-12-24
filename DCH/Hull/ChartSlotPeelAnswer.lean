module

public import DCH.Hull.ChartSlotPeelGateErase
import Mathlib.Tactic

/-! Retain a caller packet across the complete extraction sweep and public attachment. -/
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

open Merger.Physical.SourceSplice (build_chain chain_fields)
open Merger.Physical.SharedHandle (base_copy)
open Prepare.Operand.Index
variable {bs : List Bill} {ps : List Point}
namespace Answer

def Held (d : JoinDelete.Physical.Directory) (H : Rows 9) (ps : List Point) (w : Word) :=
  ∃A : List Cell,w=head A ∧ Merger.Physical.Chain H 1 A ∧ A.map Cell.point=ps ∧
    A.map Cell.base=ps.map d.base ∧ ∀x∈A,Dormant H x.addr

theorem Held.more (old : Held d H ps w) (sub : Extends H J) : Held d J ps w := by
  obtain ⟨A,rfl,ch,points,bases,dormant⟩ := old
  exact ⟨A,rfl,sub.chain ch,points,bases,fun x h => Extends.read sub (dormant x h)⟩

theorem Held.changed (old : Held d H ps w) (out : Meta H J) : Held d J ps w := by
  obtain ⟨A,rfl,ch,points,bases,dormant⟩ := old
  have eq (x) (hx : x∈A) (f) : FingerTree.Code.read J x.addr f=FingerTree.Code.read H x.addr f := by
    have link := (Chain.hasPayload ch hx).1
    rw [FingerTree.Code.read,out.same _ (read_live link)
      (neq_base (.inl rfl) (address_of_ptr link))]
    rfl
  refine ⟨A,rfl,build_chain _ ((chain_fields ch).copy ?_) ?_,points,bases,
    fun x h => (eq _ h 2).trans (dormant x h)⟩
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    exact eq x hx 1

  intro x hx
  obtain ⟨a,b⟩ := Chain.hasPayload ch hx
  exact ⟨(eq _ hx _).trans a,out.point _ b⟩

theorem unchanged (delivery : Shipment hs ranks d p H node x S n s t J xs work)
    (old : Dormant H i) {f : Fin 9} (ne : f≠6) (rd : FingerTree.Code.read H i f=some w)
    (open_ : Lift.Live H w) : FingerTree.Code.read J i f=some w := by
  obtain ⟨_,_,_,path,more,_⟩ := delivery.stage
  obtain ⟨_,_,_,_,_,_,bottom,sent,_,_⟩ := path.path
  obtain ⟨_,_,walk,g,image,fixed⟩ := sent.trace
  have clean := walk.sound (Prepare.Sound.initial bottom)
  have held (i) (hi : i∈H.keys) := fixed i (bottom.keys hi)
  have live := read_live rd
  have seen := (clean.stay _ live (fun q _ => old.passive q) f (.inl ne)).trans rd
  have here := Lift.renamed_read image seen
  rw [held _ live,Lift.live_fixed open_ held] at here
  exact Extends.read more here

theorem carried (delivery : Shipment hs ranks d p H node x S n s t J xs work)
    (ch : Merger.Physical.Chain H 1 A) (off : ∀y∈A,Dormant H y.addr) :
    Merger.Physical.Chain J 1 A := by
  induction A with
  | nil => trivial
  | cons y A ih =>
    obtain ⟨v,rd,h,g,base,tail_⟩ := ch
    have first := off y List.mem_cons_self
    have ptr : FingerTree.Code.read H y.addr 0=some (.ptr y.base) :=
      Option.map_eq_some_iff.mpr ⟨_,rd,h⟩

    have link : FingerTree.Code.read H y.addr 1=some (head A) :=
      Option.map_eq_some_iff.mpr ⟨_,rd,g⟩
    have pLive : Lift.Live H (.ptr y.base) := by
      intro i e;cases Word.ptr.inj e
      exact Finmap.mem_of_lookup_eq_some base.choose_spec.1
    have lLive : Lift.Live H (head A) := by
      intro i e
      cases A with
      | nil => cases e
      | cons z zs =>
        cases Word.ptr.inj (show Word.ptr z.addr=.ptr i from e)
        exact read_live (Chain.hasPayload tail_ List.mem_cons_self).1
    obtain ⟨r,lk,addr⟩ := Option.map_eq_some_iff.mp
      (unchanged delivery first (by decide) ptr pLive)
    have link' := unchanged delivery first (by decide) link lLive
    exact ⟨_,lk,addr,by simpa [FingerTree.Code.read,lk] using link',base_row delivery base,ih tail_ (fun z hz => off _ (.tail _ hz))⟩

theorem Held.history (old : Held d H ps w) (log : Cleanup.History hs ranks d node L H J S T bs) :
    Held d J ps w := by
  induction log with
  | nil => exact old
  | erase del _ _ _ ih =>
    obtain ⟨_,_,_,_,go,_⟩ := del.issued
    obtain ⟨A,rfl,ch,points,bases,off⟩ := old
    exact ih ⟨A,rfl,carried go ch off,points,bases,fun y hy =>
      unchanged go (off _ hy) (by decide) (off _ hy) (by intro _ e;cases e)⟩

variable {leaf owner : ℕ} {area : Rows 6} {last : ℕ → ℕ}
theorem Held.after (old : Held d H ps w)
    (pre : Prepared hs ranks d node owner frame X Y l s H m mate u K area last bs) :
    Held d K ps w := by
  obtain ⟨_,_,_,_,_,_,split_,_,stage,_⟩ := pre.phases
  obtain ⟨_,sub,_,log⟩ := split_.issued
  exact ((old.more sub).history log).changed stage.changed

end Answer

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling

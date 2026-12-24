module

public import DCH.Merger.Machine.ScanPivotNativePortTags
import Mathlib.Tactic

/-! Follow a public edit to its actual coded strike. The stamp writes only on freshly marshalled source bases. All previously hidden survivors have their old bases. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}
variable {w : Memory}
local notation "pivot" => locate es old.point


namespace Compact
open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)

namespace Zig.Port
open March Trim
open Glide (follow follow_start)
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

open PaperReplace PaperReplace.Direct
open Cslib.Algorithms.Lean
variable {c : Specialized.Setting} {v₀ : Labelled.Manager c.inner}
  {out : CallResult (Labelled.Manager c.inner)} {name : Point → ℕ} {book : LocatorTable}
local notation "src_" => (c.outer.pad I)
local notation "dst_" => (c.outer.pad (I.replace d p L))
local notation "code_" => (c.code.paint ∅ (c.outer.pad I))
local notation "code'_" => (c.code.paint ∅ (c.outer.pad (I.replace d p L)))
local notation "freshName_" => (Tie.Book.extend v₀.book.next name (I.report (I.replace d p L)))

def Shift (c : Specialized.Setting) (v₀ v₁ : Labelled.Manager c.inner)
    (I : Inputs) (d : Bool) (p : Point) (L : List Point) : Prop :=
  v₀.core.raw.base.update v₁.core.raw.base (c.code.paint ∅ (c.outer.pad I)) d
    (c.code.top (c.outer.pad I) ∅ p) (v₀.core.raw.packet d (L.map (c.code.cell ∅ d)))

theorem Tagged.update (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (fit : (target_).points⊆c.domain) (ok : I.Legal) (dis : exclusive I)
    (edit : LegalReplace I d p L) (gone : p∉L)
    (run : (Specialized.ops c).replace v₀ d (name p) L out) :
    Tagged c out.state target_ freshName_ ∧ Shift c v₀ out.state I d p L := by
  obtain ⟨idx,book,st,issued,same⟩ := state
  have old := Specialized.allowed fits ok
  have fresh := Specialized.allowed fit edit.result
  have comm := c.bracket.commute fits edit.present L
  rw [←comm] at fresh
  have legal := c.bracket.edit fits fit edit
  have found := Labelled.entry_value old legal (C:=c.code) (H:=∅) (loc:=book) (v:=v₀) issued
  change Labelled.Replace _ _ _ _ _ _ at run
  rw [same _ edit.exposed] at run
  have lead := Bordered.owner (unique fits dis)
    (Tie.leader_mem ∅ (Tie.side_in legal.present)) legal.present
  have prep : Tie.prepare src_ ∅ d p=∅ := by rw [Tie.prepare,ite_eq_left lead]
  have retired : Tie.retire (Tie.prepare src_ ∅ d p) d p=∅ := by rw [prep];cases d <;> simp [Tie.retire]
  cases run with
  | same lookup =>
    rw [found,Option.some.injEq,Prod.mk.injEq] at lookup
    exact False.elim (gone (of_decide_eq_true (Prod.mk.inj lookup.2).2))
  | @edit q ref out lookup action =>
    rw [found,Option.some.injEq,Prod.mk.injEq] at lookup
    obtain ⟨eq,pair⟩ := lookup
    obtain ⟨pointer,_⟩ := Prod.mk.inj pair
    subst q ref
    constructor
    · obtain ⟨next,post⟩ := action.correct c.cover old (Tie.Flags.empty _) st legal fresh gone
      have sent := (post.release (v:=v₀) c.cover legal fresh issued).valid
      have valid := post.valid
      rw [comm,retired] at valid sent
      rw [c.bracket.report fits fit] at sent
      exact ⟨Tie.Book.extend v₀.book.next idx fresh_,next,valid,sent,
        fun q m => Tie.Book.extend_agree same m v₀.book.next⟩
    · obtain ⟨gate,ans,start_,strike,rfl⟩ := action
      cases start_ with
      | lower test => exact (test ((Labelled.owner_read c.cover old st legal.exposed).1.trans lead)).elim
      | same test =>
        have form := Labelled.patch_form c.code old (Tie.Flags.empty _) legal fresh gone
        rw [prep] at form
        have now := form.now.domain c.code (Tie.retire ∅ d p)
        rw [←form.effect] at now
        rw [(Labelled.load_spec ..).1,Labelled.mapped] at strike
        obtain ⟨raw,step,rfl⟩ := strike
        have result := Bordered.receipt c.cover st.ready (form.old.domain c.code ∅)
          form.legal now form.removed step
        rw [←Labelled.mapped] at result
        exact result
end Zig.Port

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

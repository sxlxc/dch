module

public import DCH.Merger.Machine.ScanPivotNativeHostLane
import Mathlib.Tactic

/-! A faithful heap projection needs pointer fields of shell and handle rows only. The new extra field at a coded base never overlaps such a row because its first word is scalar. -/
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

namespace Zig.Port.Host
open March Trim
open Glide (follow follow_start)
variable {lo hi : Point}
variable {tick : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}
variable {name : Point → ℕ} {stop head_ : ℕ}

open PaperReplace PaperReplace.Direct
variable {c : Specialized.Setting} {v₀ : Labelled.Manager c.inner}
  {out : CallResult (Labelled.Manager c.inner)} {ρ : ℕ → ℕ} {key : Point → ℕ}
local notation "src_" => (c.outer.pad I)
local notation "code_" => (c.code.paint ∅ (c.outer.pad I))
local notation "pad_" => (c.inner.pad v₀.core.raw.inputs)
local notation "heap_" => (v₀.core.raw.store.source.heap)
local notation "ref_" => (address c v₀ I)
local notation "link_" => (ρ ∘ address c v₀ I)
local notation "before_" => (c.outer.inner.left)
local notation "after_" => (c.outer.inner.right)

variable {endA endB prev cur : Word}

namespace Zip
variable {f : File}

structure Detail (h : Storage) (ρ : ℕ → ℕ) (k : Storage) : Prop extends Plane h ρ k where
  scalar : ∀i x,FingerTree.Code.read h i 0=some (.scalar x) →
    FingerTree.Code.read k (ρ i) 0=some (.scalar x)
  more : ∀i f j,f=1 ∨ f=3 ∨ f=4 → FingerTree.Code.read h i f=some (.ptr j) →
    FingerTree.Code.read k (ρ i) f=some (.ptr (ρ j))
  shell : ∀i b j,FingerTree.Code.read h i 0=some (.ptr b) →
    FingerTree.Code.read h i 2=some (.ptr j) → FingerTree.Code.read k (ρ i) 2=some (.ptr (ρ j))

def rimSide (c : Specialized.Setting) (d : Bool) : Point :=
  if d then c.outer.gate.left else c.outer.inner.left

def rimStop (c : Specialized.Setting) (d : Bool) : Point :=
  if d then c.outer.gate.right else c.outer.inner.right

theorem padded (c : Specialized.Setting) (d : Bool) (I : Inputs) :
    ∃p q,(c.outer.pad I).side d=p::rimSide c d::(I.side d++[rimStop c d,q]) := by
  cases d
  · exact ⟨c.outer.outer.left,c.outer.outer.right,by
      simp [Rim.Frame.pad,Inputs.side,Rim.Frame.left,Rim.Ends.wrap,List.append_assoc,rimSide,rimStop]⟩
  · exact ⟨c.outer.hidden.left,c.outer.hidden.right,by
      simp [Rim.Frame.pad,Inputs.side,Rim.Frame.right,Rim.Ends.wrap,List.append_assoc,rimSide,rimStop]⟩

theorem top (fits : I.points⊆c.domain) (dis : exclusive I) (m : q∈(src_).side d) :
    c.code.top src_ ∅ q=c.code.cell ∅ d q := by
  have lead := Bordered.owner (unique fits dis) (Tie.leader_mem ∅ (Tie.side_in m)) m
  simp only [Tie.Coding.top,Function.comp_apply,Tie.key,lead];rfl

def sheet (v₀ : Labelled.Manager c.inner) (d : Bool) :=
  shell v₀.core.raw.store.source.heap d v₀.core.raw.store.loc

theorem sheet_row (state : Tagged c v₀ I name) {p : Point} (m : p∈(pad_).side d) :
    let id := sheet (c:=c) v₀ d p
    let handle := v₀.core.raw.store.loc p
    let base := v₀.core.raw.base d p
    FingerTree.Code.read heap_ handle (SharedHandle.side d)=some (.ptr id) ∧
      FingerTree.Code.read heap_ id 2=some (.ptr handle) ∧
      FingerTree.Code.read heap_ id 0=some (.ptr base) ∧
      FingerTree.Code.read heap_ base 0=some (.scalar p.1) := by
  obtain ⟨_,_,st,_⟩ := state
  obtain ⟨_,ready⟩ := (show v₀.core.raw.store.model.Valid from st.ready.2.1).bridge.ready
  obtain ⟨x,hx,rfl⟩ := ready.find m
  obtain ⟨e,he,oc,_,id⟩ := ready.members hx
  obtain ⟨_,hand⟩ := (ready.refs _ he).1
  change v₀.core.raw.store.loc x.point=e.addr at id
  have front := hand.shell d
  rw [oc] at front
  have edge : FingerTree.Code.read heap_ (v₀.core.raw.store.loc x.point) (SharedHandle.side d)=
      some (.ptr x.addr) := id ▸ front
  have eq : sheet (c:=c) v₀ d x.point=x.addr := by simp [sheet,shell,byField,edge]
  have key : v₀.core.raw.base d x.point=x.base := ready.base_id hx
  obtain ⟨_,primary,row,lk,one,_⟩ := hand.rows d x oc
  dsimp only
  rw [eq,key]
  exact ⟨edge,id ▸ (ready.refs _ he).2.1 _ _ oc,primary,
    by change (heap_).lookup x.base=some row at lk;simp [FingerTree.Code.read,lk,one]⟩

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

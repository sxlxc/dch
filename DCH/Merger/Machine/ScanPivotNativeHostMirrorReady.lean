module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorTable
import Mathlib.Tactic

/-! Reconstruct Ready directly from the relocated carrier. The additional directory condition refers only to the two header parent fields. -/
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

local notation "end_" => (rimStop c d)
local notation "rim_" => (rimSide c d)
local notation "peer_" => (ρ ∘ peer c v₀ d)
local notation "base_" => (ρ ∘ source c v₀ d)
local notation "shell_" => (shell w.heap d loc)
local notation "file_" => (File.mk shell_ peer_ base_ loc link_)

local notation "codeNext_" => (out.state.core.raw.store.source.heap)
local notation "next_" => (address c out.state (I.replace d p L))
local notation "oldLink_" => (ρ ∘ address c v₀ I)
local notation "newLink_" => (ρ ∘ address c out.state (I.replace d p L))
local notation "freshName_" => (Tie.Book.extend v₀.book.next name (I.report (I.replace d p L)))

variable {raw : CallResult (Bordered.State c.inner)}
local notation "raw_" => Operations.replace (Bordered.ops c.inner) v₀.core.raw d (ref_ p) (L.map (c.code.cell ∅ d))

variable {P₀ : Routine 10 9} {K work peak : ℕ} {m₀ : Local}

namespace Mirror
open HeapFrame (Names)
variable {φ : Names}

open BridgeCode.Capture
variable {chains : Bool → List Cell} {room : Point → Bool → ℕ} {slots : Bool → Point → Bool → Option ℕ}
variable {W : SourceImage I} {entry after : Mem}

local notation "hidden_" => (v₀.core.raw.store.source)
local notation "tip_" => (c.code.top (c.outer.pad I) ∅ p)
local notation "data_" => (L.map (c.code.cell ∅ d))
local notation "bound_" => (φ (address c v₀ I p))

variable {α : Fin 185 → Word} {β : Fin 3 → Word} {P₁ : Routine 192 9}

theorem View.handle (v : View h φ k) {j : ℕ} {g : Alignment.Group}
    (ok : SharedHandle.Valid h i p j g.owners) :
    SharedHandle.Valid k (φ i) p (φ j) (group φ g).owners := by
  refine ⟨⟨v.get _ _ _ (.inl (by decide)) ok.primary,?_⟩,?_,?_⟩
  · intro d
    have rd := v.get _ _ _ (.inl (by cases d <;> decide)) (ok.shell d)
    rw [owners]
    cases m : g.owners.atSide d <;> rw [m] at rd <;> exact rd
  · obtain ⟨d,z,oc,same⟩ := ok.owned
    exact ⟨d,cell φ z,by rw [owners,oc];rfl,congrArg _ same⟩
  intro d z m
  rw [owners] at m
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp m
  exact ⟨(ok.rows d x hx).1,v.payload (ok.rows d x hx).2⟩

theorem View.ref (v : View a.heap φ k) (old : SharedHandle.Creation.Ready a I dir l r A B es)
    {e : Item} (he : e∈es) :
    (∃base,SharedHandle.Valid k (item φ e).addr (item φ e).group.primary.point base (item φ e).group.owners) ∧
    Backlinks k (item φ e).addr (item φ e).group.owners ∧
    FingerTree.Code.read k (item φ e).addr 8=some (.ptr (φ dir)) ∧
    FingerTree.Code.read k (item φ e).addr 2=some (markWord I.visible (es.map (item φ)) (item φ e).group.primary.point) := by
  obtain ⟨⟨base,ok⟩,back,par,mark⟩ := old.refs _ he
  rw [primary]
  refine ⟨⟨_,v.handle (g:=e.group) ok⟩,?_,v.get _ _ _ (.inl (by decide)) par,?_⟩
  · intro d z occ
    change (group φ e.group).owners.atSide d=some z at occ
    rw [owners] at occ
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp occ
    exact v.get _ _ _ (.inr ⟨_,(ok.rows _ _ hx).2.1⟩) (back _ _ hx)
  have got := v.get _ _ _ (.inr ⟨_,ok.primary⟩) mark
  unfold markWord at got ⊢
  by_cases mem : e.group.primary.point∈I.visible
  · rw [ite_eq_left mem,locate_relocated φ old
      (points_of_ready old (Tie.visible_point mem))]
    rw [ite_eq_left mem] at got
    exact got
  rw [ite_eq_right mem] at got ⊢
  exact got

def parents (h : Storage) (φ : Names) (dir l r : ℕ) :=
  ∀d,FingerTree.Code.read h (φ (headers l r d)) 2=some (.ptr (φ dir))

def inside (k : Storage) (dir : ℕ) : Memory := ⟨fun _ => .ptr dir,k⟩

theorem table (v : View a.heap φ k) (old : SharedHandle.Creation.Ready a I dir l r A B es)
    (up : parents k φ dir l r) :
    SharedHandle.Creation.Ready (inside k (φ dir)) I (φ dir) (φ l) (φ r) (A.map (cell φ))
      (B.map (cell φ)) (es.map (item φ)) := by
  have header (d : Bool) : headers (φ l) (φ r) d=φ (headers l r d) := by cases d <;> rfl
  have root : SharedHandle.Directory k (φ dir) (headers (φ l) (φ r)) := by
    refine ⟨fun d => ?_,fun d => ?_⟩ <;> rw [header]
    · exact v.get _ _ _ (.inl (by cases d <;> decide)) (old.directory.header d)
    exact up _
  refine ⟨old.legal,⟨rfl,root.header false,root.header true,
      v.thread old.roots.leftSource,v.thread old.roots.rightSource⟩,root,?_,?_,?_,?_,?_,?_,?_,
      reserved_relocated φ old.reserved,?_,?_⟩
  · rw [List.map_map];exact old.left
  · rw [List.map_map];exact old.right
  · rw [ids_relocated];exact old.shells.map φ.injective
  · rw [address_relocated];exact old.handles.map φ.injective
  · rw [points_relocated];exact old.points
  · intro d;rw [sides_relocated,old.side];cases d <;> rfl
  · intro e m
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
    exact v.ref old hx
  · rw [address_relocated,ids_relocated]
    exact List.disjoint_map φ.injective old.separate
  intro e m
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
  obtain ⟨hl,hr,hdir⟩ := old.privateHeaders _ hx
  exact ⟨φ.injective.ne hl,φ.injective.ne hr,φ.injective.ne hdir⟩

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

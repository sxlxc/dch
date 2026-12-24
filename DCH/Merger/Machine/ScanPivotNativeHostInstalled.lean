module

public import DCH.Merger.Machine.ScanPivotNativeHostInstall
import Mathlib.Tactic

/-! Two protected directory writes preserve both the compact resident image and the entire relocated coded source. -/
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

theorem Installed.moved (act : Installed h k dir head_ stop) {base : Storage}
    (img : Image base ρ h dir l r A B loc) : Image base ρ k dir l r A B loc := by
  refine ⟨img.lay.pass ?_,img.apart,fun _ m => act.keys ▸ img.live _ m⟩
  intro i hi f z rd
  have ne : ρ i≠dir := fun e => (img.apart _ hi).1 (List.mem_cons.mpr (.inl e))
  rw [FingerTree.Code.read,act.outside _ ne]
  exact rd

theorem Installed.stored (act : Installed h k dir head_ stop) (ne : ∀d,headers l r d≠dir)
    (old : Stored D dir l r A B I loc h) : Stored D dir l r A B I loc k := by
  obtain ⟨reg,v⟩ := old.1.index
  have live (i : ℕ) (hi : i≠dir) (u : Fin 9) :
      FingerTree.Code.read k i u=FingerTree.Code.read h i u := by
    rw [FingerTree.Code.read,act.outside _ hi];rfl
  have shell (x : Cell) (m : x∈A++B) : x.addr≠dir := fun e =>
    v.reserved (List.mem_cons_self (a:=dir))
      (List.mem_append_left _ (e ▸ List.mem_map_of_mem (f:=Cell.addr) m))
  have base (x : Cell) (m : x∈A++B) (pay : Base h x) : Base k x := by
    have outside : x.base≠dir := fun e => v.reserved (List.mem_cons_self (a:=dir))
      (List.mem_append_right _ (e ▸ List.mem_map_of_mem (f:=Cell.base) m))
    simpa only [Base,act.outside _ outside] using (show Base h x from pay)
  have same (q) (m : q∈(A++B).map Cell.point) (u : Fin 9) :=
    live _ (v.privateHeaders q m).2.2 u
  have thread (d) : Thread k (headers l r d) (cells d A B) := by
    have prior : Thread h (headers l r d) (cells d A B) := by
      cases d <;> first | exact v.roots.leftSource | exact v.roots.rightSource
    have pass {i : ℕ} (m : i∈headers l r d::(cells d A B).map Cell.addr) : i≠dir := by
      rcases List.mem_cons.mp m with rfl|m
      · exact ne _
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp m
      exact shell _ (Retained.side_in hc)
    have fw := prior.forward.copy (fun i m => live _ (pass m) _)
    have bw := prior.backward.copy (fun i m => live _ (pass (by simpa using m)) _)
    refine ⟨fw,bw,prior.unique,build_chain _ fw.2 ?_⟩
    intro c hc
    have pay := Chain.hasPayload prior.cells hc
    exact ⟨(live _ (shell _ (Retained.side_in hc)) _).trans pay.1,base _ (Retained.side_in hc) pay.2⟩
  have data : SharedHandle.Directory k dir (headers l r) := ⟨fun d =>
    (act.kept _ (by cases d <;> decide) (by cases d <;> decide)).trans (v.directory.header d),
    fun d => (live _ (ne d) _).trans (v.directory.parent d)⟩
  have site (q) (hq : q∈I.points) : q∈(A++B).map Cell.point := by
    rw [List.map_append,v.left,v.right]
    exact List.mem_append.mpr ((Finset.mem_union.mp hq).imp List.mem_toFinset.mp List.mem_toFinset.mp)
  have vis (i) (m : i∈I.visible.map loc) (u : Fin 9) :
      FingerTree.Code.read k i u=FingerTree.Code.read h i u := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
    exact same _ (site _ (Tie.visible_point hq)) _
  refine ⟨⟨⟨reg,v.legal,⟨v.roots.current,data.header false,data.header true,thread false,thread true⟩,data,
    v.left,v.right,v.unique,v.reserved,v.uniqueHandle,v.separate,v.privateHeaders,?_⟩,old.1.bases,
    ⟨old.1.neighbors.forward.copy (fun _ m => vis _ m _),
      old.1.neighbors.backward.copy (fun _ m => vis _ (List.mem_reverse.mp m) _)⟩,
    fun q hv => by
      obtain ⟨z,read_,spec⟩ := old.1.bridges _ hv
      exact ⟨z,(same _ (site _ (Tie.visible_point hv)) _).trans read_,spec⟩⟩,
    fun q m hidden => (same q (site _ m) _).trans (old.2 _ m hidden)⟩
  intro p hp
  obtain ⟨⟨b,s⟩,back,parent,flag⟩ := v.refs p hp
  have mem {g c} (oc : (occurrences A B p).atSide g=some c) : c∈A++B := by
    rw [occurrence_side] at oc;exact Retained.side_in (List.mem_of_find?_eq_some oc)
  exact ⟨⟨b,⟨⟨(same _ hp _).trans s.primary,fun d => (same _ hp _).trans (s.shell d)⟩,
    s.owned,fun d c oc => ⟨(s.rows d c oc).1,(live _ (shell _ (mem oc)) _).trans (s.rows d c oc).2.1,
      base _ (mem oc) (s.rows d c oc).2.2⟩⟩⟩,
    fun d c oc => (live _ (shell _ (mem oc)) _).trans (back d c oc),
    (same _ hp _).trans parent,(same _ hp _).trans flag⟩

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed

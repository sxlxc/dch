module

public import DCH.Hull.ChartSlotPeelShelterLoop
public import DCH.Hull.ChartSlotGroveSwap
public import DCH.Hull.ChartSlotGroveIndexWeighed
public import DCH.Hull.ChartSlotGrovePortalEntry
import Mathlib.Tactic

/-! Translating the arena preserves both initialization and already installed predecessor links. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
open PointerMachine HeapFrame Kinetic JoinDelete.Physical
open Merger.Physical (Extends head)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read Links nextAt build_chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SharedHandle (base_copy)
open Merger.Physical.SharedHandle.Retained (read_live)
open Wire (pair Vertex)
open scoped Classical

variable {H J K : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {A B X Y : List Vertex} {S T : Finset Point}
  {x y : Vertex} {lo hi : Word} {s t : Store 16 9} {p : Point}

open Merger.Physical (Base)
open JoinDelete.Physical.ForkPath.Borrowed
open SingletonEdit.Upper (side)
open Wire (Scanned)

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {ranks : Finset ℕ} {v : Layer hs ranks d p H}
  {I : Merger.Inputs} {loc name : Point → ℕ} {dir ll rr : ℕ}
  {P Q U V E F Z W : List Vertex} {skipped : List Point}
  {b a c u : Store 16 9} {w : Word}

local notation "report_" => (packet v.lines p)
local notation "lowerRows" => v.pair.fork.lowerCache
local notation "upperRows" => v.pair.fork.upperCache

open Parametric
open Outer (Block)


variable {L D : Rows 9} {n : ℕ} {out prior : Block rep} {z : Vertex}
  {Sound : Rows 9 → Rows 9 → Finset Point → Prop}


variable {l : Block rep}
open JoinDelete.Physical.JoinFork (extends_mem)
variable {work : ℕ} {xs : List (Finset Point)}


open JoinDelete.ReplyPath (credit)
variable {funds held leftCash rightCash reserve before after : ℕ}
open Lift (moved directory renamed_read renamed_links)
open Merger.Physical.SharedHandle.Alignment (locate)
open JoinDelete (inputsAt)
variable {g : Names}

theorem LinkedNow.embed (linked : LinkedNow H I loc) (emb : Embeds g ∅ H K) :
    LinkedNow K I (g ∘ loc) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [←List.map_map];exact renamed_links emb linked.near.forward
  · rw [←List.map_map,←List.map_reverse];exact renamed_links emb linked.near.backward
  intro p hp
  obtain ⟨q,prev,rule⟩ := linked.bridges p hp
  exact ⟨q,by cases q <;> exact renamed_read emb prev,rule⟩

theorem mode_embed (q : Wire.Mounted H J d S T A B i j child leaf root)
    (prev : Embeds g ∅ H L) (emb : Embeds g ∅ J K)
    (mode : Loaded q reserve) :
    Loaded (q.rename prev emb) reserve := by
  let now := q.rename prev emb
  let low := g ∘ locate q.fork.lowerCache.entries
  let high := g ∘ locate q.fork.upperCache.entries
  have copied (x : Vertex) (hx : x∈now.fork.lower) :
      Wire.word K x.addr 3=some (.ptr (low x.point)) := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact renamed_read emb (q.location_low hy).handleAt
  rcases mode with ⟨cold,budget⟩|active
  · refine .inl ⟨?_,budget⟩
    intro p hp
    have hit := hp
    rw [JoinDelete.inputsAt_visible,←now.fork.lowerHull.points] at hit
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hit
    have eq : locate now.fork.lowerCache.entries z.point=low z.point :=
      Word.ptr.inj (Option.some.inj ((now.location_low hz).handleAt.symm.trans (copied z hz)))
    rw [eq]
    exact renamed_read emb (cold _ hp)
  right
  refine Online.of_rows (active.1.embed emb) (active.2.embed emb) copied ?_
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact renamed_read emb (q.location_high hy).handleAt

theorem InstalledTree.rename (tree : InstalledTree hs ranks d H l node X funds)
    (emb : Embeds g ∅ H K) (held : ∀i∈ranks,g i=i) :
    InstalledTree hs ranks (directory g d) K l (g node) (X.map (moved g)) funds := by
  induction tree generalizing K with
  | tip live mem =>
    refine .tip (live.rename emb) ⟨mem.unit,mem.small,?_,?_,?_,?_,by simp⟩
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact renamed_read emb (mem.bottom _ hy)
    · intro hit
      exact mem.away (g.injective (held _ hit) ▸ hit)
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      change g y.addr∉ranks
      intro hit
      exact mem.detached _ hy (g.injective (held _ hit) ▸ hit)
    · intro i hi
      rw [←held i hi]
      exact emb.member (mem.controller hi)
  | branch points size balanced fork _ _ dis live index mode supply ih₁ ih₂ =>
    have prev := sub_image fork.extends_ emb
    exact .branch points size balanced (fork.rename prev emb) (ih₁ prev) (ih₂ prev) dis (live.rename emb) (index.rename prev emb)
      (fun h => mode_embed fork prev emb (mode h)) supply


open Lift
variable {e : JoinDelete.Physical.Directory}
theorem InstalledTree.change (old : InstalledTree hs ranks d H l node X funds)
    (same : ∀p∈l.lines,e.base p=d.base p) :
    InstalledTree hs ranks e H l node X funds := by
  induction old with
  | tip live mem =>
    exact .tip (at_root ((live.rootAt rfl).move (e:=e) (K:=_) (fun _ _ => id) same)) mem
  | branch points size balanced fork _ _ apart live index mode supply ih₁ ih₂ =>
    rw [points] at same
    exact .branch points size balanced (fork.change (e:=e)
      (fun _ hp => same _ (upperVertices_subset _ (mem_upperChain.mp hp))))
      (ih₁ (fun _ h => same _ (Finset.mem_union_left _ h)))
      (ih₂ (fun _ h => same _ (Finset.mem_union_right _ h))) apart
      (at_root ((live.rootAt rfl).move (e:=e) (K:=_) (fun _ _ => id) same)) index mode supply

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index

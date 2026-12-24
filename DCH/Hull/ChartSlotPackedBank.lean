module

public import DCH.Hull.ChartSlotPackedRank
public import DCH.Hull.ChartGroupPackedPublish
import Mathlib.Tactic

/-! Keep the five rank ports and incoming singleton live across publication on a shared six-field heap. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

open Merger.Physical.BridgeCode (Script Atom ops assign)
variable {K J : Rows 9} {g : Names} {u t : Host 24} {b : Block rep} {x : Word}

abbrev Extra := Fin 6 → Word
abbrev Engine := PointerMachine.Store ((24+2)+6) 6
abbrev Action32 := Routine ((24+2)+6) 6

theorem Start.put (ok : Start t w frame H mate) (i : Fin 24) (hw : Live H x) :
    Start (t.put (reg i) x) w frame H mate := by
  refine ⟨?_,ok.data.union,ok.data.disjoint,?_,ok.data.heap,fun _ => rfl⟩
  · have eq : (t.put (reg i) x).reg ∘ reg=Function.update (t.reg ∘ reg) i x := by
      funext j
      by_cases same : j=i
      · subst j;simp [Store.put]
      have ne : reg j≠reg i := fun h => same (Fin.ext (congrArg (@Fin.val (24+2)) h))
      simp [Store.put,same,ne]
    rw [eq];exact ok.ready.set i hw
  · have ne : (head : Index 24)≠reg i := by unfold head reg; intro bad;have := congrArg Fin.val bad; simp at this;omega
    simp [Store.put,ne];exact ok.data.release

theorem live_more (ext : Extends H K) (live : Live H x) : Live K x := by
  intro i hit
  obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (live i hit)
  exact Finmap.mem_of_lookup_eq_some (ext _ _ rd)

theorem points_more (q : PointsTo d H x b) (ext : Extends H K)
    (fixed : ∀i∈H.keys,g i=i) : PointsTo (directory g d) K x b := by
  obtain ⟨ok,⟨p⟩⟩ := q
  refine ⟨ok,⟨p.node,p.cells,p.handle,p.thread.extend ext,⟨ext.chain p.hull.chain,
    p.hull.points,?_⟩,Merger.Physical.SourceSplice.Extends.read ext p.count,(Above.extend ext).paths p.vertical⟩⟩
  intro c hc
  exact (p.hull.handles c hc).trans
    (fixed _ (old_base p (p.hull.points ▸ List.mem_map_of_mem hc))).symm

def saved (s : Host 24) : Extra := ![s.reg 5,s.reg 10,s.reg 12,s.reg 13,s.reg 14,s.reg 22]
def stash : Script ((24+2)+6) 6 := ops [
  .assignment (.copy 5 26),.assignment (.copy 10 27),.assignment (.copy 12 28),
  .assignment (.copy 13 29),.assignment (.copy 14 30),.assignment (.copy 22 31)]
def recoverLeaf : Script ((24+2)+6) 6 := assign (.copy 31 22)

def recoverRank : Script ((24+2)+6) 6 := ops [
  .assignment (.copy 26 5),.assignment (.copy 27 10),.assignment (.copy 28 12),
  .assignment (.copy 29 13),.assignment (.copy 30 14),.assignment (.copy 4 16),
  .assignment (.copy 4 17),.assignment (.copy 4 18),.assignment (.copy 6 19)]

def wired (s t : Host 24) : Host 24 :=
  ((((((((t.put 5 (s.reg 5)).put 10 (s.reg 10)).put 12 (s.reg 12)).put 13 (s.reg 13)).put 14
    (s.reg 14)).put 16 (t.reg 4)).put 17 (t.reg 4)).put 18 (t.reg 4)).put 19 (t.reg 6)

theorem stash_runs (s : Host 24) (x : Extra) :
    (stash.code 0).Runs (s.extend x) (s.extend (saved s)) 12 s.size := by
  have ev : stash.exec (s.extend x)=some (s.extend (saved s)) := by
    simp only [stash,ops,Script.exec,Atom.exec,Assignment.eval,Option.bind_some,Store.put,
      Option.some.injEq,Store.extend,PointerMachine.Store.mk.injEq,and_true]
    funext i;fin_cases i <;> rfl
  exact (stash.sound 0 ev).1

theorem recover_leaf_runs (s t : Host 24) :
    (recoverLeaf.code 0).Runs (t.extend (saved s))
      ((t.put 22 (s.reg 22)).extend (saved s)) 2 t.size := by
  have ev : recoverLeaf.exec (t.extend (saved s))=some ((t.put 22 (s.reg 22)).extend (saved s)) := by
    simp only [recoverLeaf,assign,Script.exec,Atom.exec,Assignment.eval,Store.put,
      Option.some.injEq,Store.extend,PointerMachine.Store.mk.injEq,and_true]
    funext i;fin_cases i <;> rfl
  exact (recoverLeaf.sound 0 ev).1.mono (by decide) le_rfl

theorem recover_rank_runs (s t : Host 24) :
    (recoverRank.code 0).Runs (t.extend (saved s))
      ((wired s t).extend (saved s)) 18 t.size := by
  have ev : recoverRank.exec (t.extend (saved s))=some ((wired s t).extend (saved s)) := by
    simp only [recoverRank,ops,Script.exec,Atom.exec,Assignment.eval,Option.bind_some,wired,Store.put,
      Option.some.injEq,Store.extend,PointerMachine.Store.mk.injEq,and_true]
    funext i;fin_cases i <;> rfl
  exact (recoverRank.sound 0 ev).1

theorem wired_start (s t : Host 24) (live : Opened H (s.reg ∘ reg))
    (now : Start t w frame K mate) (ext : Extends H K) : Start (wired s t) w frame K mate := by
  have a := now.put 5 (live_more ext (live.2 5))
  have b := a.put 10 (live_more ext (live.2 10))
  have c := b.put 12 (live_more ext (live.2 12))
  have d := c.put 13 (live_more ext (live.2 13))
  have e := d.put 14 (live_more ext (live.2 14))
  have f := e.put 16 (now.ready.2 4)
  have g := f.put 17 (now.ready.2 4)
  have h := g.put 18 (now.ready.2 4)
  exact h.put 19 (now.ready.2 6)

theorem wired_state (s t : Host 24) (K : Rows 9) {v : Tagged hs hp j}
    (ok : Blocks.State v db ids (slotBank (window s H) m) m) :
    Blocks.State v db ids (slotBank (window (wired s t) K) m) m :=
  ⟨⟨ok.ready.root,ok.ready.level,ok.ready.pool,ok.ready.rank,ok.ready.separated,
    ok.ready.release⟩,ok.space⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift

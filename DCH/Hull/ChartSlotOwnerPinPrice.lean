module

public import DCH.Hull.ChartSlotOwnerPinBudget
import Mathlib.Tactic

/-! The same charged insertion prepays the return stack. The positive erase walks only distinct occurrences losing their credit on this deletion. -/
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

namespace Owner
open IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
variable {c : Config} {p : Point} {v : Tagged hs hp j} {s : Desk}
  {g : Point → ℕ} {book next after : Rows 6} {slot : Word} {ps : List Point}

variable {t : Desk} {z : Rows 6} {n : ℕ} {r : Option FallbackRow}
  {big : 256≤j} {live : p∈v.data.live}

theorem private_size (eq : s.heap=w ∪ frame) (dis : w.Disjoint frame) :
    s.size=w.keys.card+frame.keys.card := by
  have union : s.heap.keys=w.keys∪frame.keys := by rw [eq];ext;simp [Finmap.mem_keys]
  exact (congrArg Finset.card union).trans
    (Finset.card_union_of_disjoint (Finset.disjoint_left.mpr dis))

theorem bases_distinct (pt : ∀q∈v.data.live,Paired c H w mate d q) (live : p∈v.data.live) :
    ∀q∈v.data.live.erase p,d.base q≠d.base p := by
  intro q h eq
  obtain ⟨_,rd,x,y⟩ := (pt _ (Finset.mem_of_mem_erase h)).1
  obtain ⟨_,hit,a,b⟩ := (pt _ live).1
  rw [eq] at rd
  cases Option.some.inj (rd.symm.trans hit)
  exact (Finset.mem_erase.mp h).1 (Prod.ext (Word.scalar.inj (x.symm.trans a))
    (Word.scalar.inj (y.symm.trans b)))

theorem descent_prepaid (entry : Positive v p big live db m H d s)
    (ok : Lift.Layout c v d db ids s m w H mate r)
    (eq : s.heap=w ∪ frame) (dis : w.Disjoint frame) :
    let b := (v.erase p big live).ret
    ∃t z K n, Descent.program.Runs s t (15*n+11) s.size ∧ Descent.Untouched s t ∧
      Descent.Ready t K mate z frame ∧ Kept H w mate K z mate ∧ Backlinks H K n ∧
      Reached v p big live db m H K d n t ∧
      (15*n+11) + 15*reserve z K d b.data.live ≤ 15*reserve w H d v.data.live := by
  obtain ⟨t,z,K,n,run,held,ready,keep,change,hit⟩ := descent_runs entry ok.ranks eq dis
  refine ⟨t,z,K,n,run,held,ready,keep,change,hit,?_⟩
  obtain ⟨q,x,_,_,_,_,_,_,_,path,_⟩ := hit.rooted
  have cap := run.output_size
  rw [private_size eq dis,private_size ready.heap ready.dis] at cap
  have bound := reserve_erase (w:=w) ready.packed_ (fun _ _ _ occ => change.occ occ)
    path live (bases_distinct ok.points live) (k:=0) (by omega)
  rw [erased_live]
  omega

set_option maxRecDepth 4096 in
theorem publishPinned_budget (v : Tagged hs hp j) (p : Point) (big room fresh_)
    (s : Desk) (ok : Lift.Layout c v d db ids s m w H mate r)
    (eq : s.heap=w ∪ (book ∪ frame)) (dis : w.Disjoint (book ∪ frame))
    (apart : book.Disjoint frame) (old : Pins v db g book m H d)
    (dir : Directory c g book frame (v.add p big room fresh_).ret.data.live)
    (x : s.reg 0=.scalar p.1) (y : s.reg 1=.scalar p.2)
    (arg : s.reg 32=exponent c p) (handle : s.reg 33=incidence c p)
    (active : c.line (c.tag p)) (tag : c.tag=(v.add p big room fresh_).ret.book.tag) :
    let b := (v.add p big room fresh_).ret
    let job := Journal.emitAdd v p big room fresh_
    let row := ensureRow c p r
    ∃t k z K mate' d' e js next,
      publishPinned.Runs s t (2169*(j+1)+80075*job.primary+1467) (s.size+334*job.primary+30) ∧
      Lift.Layout c b d' e js t k z K mate' (some row) ∧
      t.heap=z ∪ (next ∪ frame) ∧ z.Disjoint (next ∪ frame) ∧ next.Disjoint frame ∧
      Spared H w mate K z mate' ∧ db.Extends e ∧ (∀q∈v.data.live,d'.base q=d.base q) ∧
      Writer.Ready c (fixedRows K z mate') row (t.reg 19) job.journal.ret ∧ Pins b e g next k K d' ∧
      ((2169*(j+1)+80075*job.primary+1467) + 15*reserve z K d' b.data.live ≤
        15*reserve w H d v.data.live + (2169*(j+1)+85085*job.primary+1917)) ∧
      ∃u,u∈b.data.frame.epoch.head.ranks.flatten ∧
        ∃q : Root d' K (b.data.frame.epoch.head.blocks.get u).lines (content k e u).block,
          Planted g q.cells (.ptr (e.addr u)) book next := by
  obtain ⟨t,k,z,K,mate',d',e,js,next,run,done_,union,free,apart',spare,grow,base,
      fresh,⟨slot,route⟩,queue,pos,detail⟩ :=
    publishPinned_fresh v p big room fresh_ s ok eq dis apart old dir x y arg handle active tag
  refine ⟨t,k,z,K,mate',d',e,js,next,run,done_,union,free,apart',spare,grow,base,queue,pos,?_,detail⟩
  obtain ⟨_,_,_,plant⟩ := detail
  have cap := run.output_size
  rw [private_size eq dis,private_size union free,Finmap.keys_union,Finmap.keys_union,plant.keys] at cap
  obtain ⟨_,_,occ⟩ := done_.ranks
  have bound := reserve_insert (w:=w) occ.start.data.heap (routed_survives route) base fresh
    (k:=334*(Journal.emitAdd v p big room fresh_).primary+30) (by omega)
  have lines : (v.add p big room fresh_).ret.data.live=insert p v.data.live :=
    (v.data.frame.add p big room fresh_).geometry
  rw [lines]
  omega

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift

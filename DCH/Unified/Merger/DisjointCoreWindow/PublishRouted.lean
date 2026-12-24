module
public import DCH.Unified.Merger.DisjointCoreWindow.DeliverSides
public import DCH.Unified.Merger.DisjointCoreWindow.QueueSides
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace SideQueue

open TaggedLane
open FingerTree24Mut (Step)
open Cursor (ranges Valid)

open Cursor (keys Published)
open WindowQueue (Rows)

def publishRouted (b : Bool) : Step 124 10 :=
  .seqList [.copy 1 37,.copy 2 38,fetchBoth b,Cursor.start,.copy 38 1,Cursor.start,
    .copy 37 1,.copy 38 2]

variable {s t : ArchivePath.State} {h g f : Heap} {zs : List SiteData} {b : Bool}
  {ws : Bool → Interval}

theorem publishRouted_exec (sp : Split s.heap h f) (rows : ∀ d, Rows h (side zs d))
    (nd : ((side zs false ++ side zs true).flatMap keys).Nodup)
    (small : (side zs false).length + (side zs true).length ≤ 32)
    (heads : ∀ d, s.reg (head d) = front ((side zs d).map SiteData.addr))
    (rd : Both s b ws) :
    ∃ t g, (publishRouted b).exec s = some t ∧ Split t.heap g f ∧ g.keys = h.keys ∧
      (∀ d, Published (table ws) g (side zs d)) ∧
      (∀ i ∉ zs.flatMap keys, g.lookup i = h.lookup i) ∧
      (∀ d, t.reg (head d) = front ((side zs d).map SiteData.addr)) ∧
      ∀ i, 19 ≤ i.val → i.val ≤ 21 → t.reg i = s.reg i := by
  let u := (s.put 37 (s.reg 1)).put 38 (s.reg 2)
  have both : Both u b ws := ⟨⟨rd.1.1,rd.1.2.1,rd.1.2.2⟩,rd.2⟩
  obtain ⟨v,ev,hp,tab,keep⟩ := fetchBoth_exec both
  rw [List.flatMap_append] at nd
  obtain ⟨l,r,apart⟩ := List.nodup_append.mp nd
  obtain ⟨y,k,left,part,ks,pub,away,save,_⟩ := Cursor.start_exec (s:=v)
    (hp.symm ▸ (show Split u.heap h f from sp)) ((keep 1 (by decide)).trans (heads false))
    (rows false) l (by omega)
  let m := y.put 1 (y.reg 38)
  have cur : m.reg 1 = front ((side zs true).map SiteData.addr) :=
    (save 38 (by decide)).trans ((keep 38 (by decide)).trans (heads true))
  have more := Cursor.moveRows (g:=k) (rows true) fun i mi =>
    away i (fun hit => apart _ hit _ mi rfl)
  obtain ⟨q,g,right,final,sz,last,other,stable,_⟩ := Cursor.start_exec (s:=m)
    part cur more r (by omega)
  have same : ranges m = ranges v := by
    have eq : ranges m = ranges y := by funext d;cases d <;> rfl
    rw [eq]
    funext d
    unfold ranges
    rw [save 7 (by decide),save 8 (by decide),save 9 (by decide),save 10 (by decide),
      save 11 (by decide),save 12 (by decide),save 13 (by decide),save 14 (by decide)]
  rw [same,tab] at last
  rw [tab] at pub
  let t := (q.put 1 (q.reg 37)).put 2 (q.reg 38)
  have preserved (i : Port) (h : 19 ≤ i.val ∧ i.val ≤ 21 ∨ 37 ≤ i.val) : q.reg i = u.reg i := by
    have ne : i ≠ 1 := by rintro rfl;exact absurd h (by decide)
    have eq : m.reg i = y.reg i := Function.update_of_ne ne ..
    rw [stable i (by omega),eq,
      save i (by omega),keep i (by omega)]
  refine ⟨t,g,?_,final,sz.trans ks,?_,fun i m => (other i (mt subkeys m)).trans
    (away i (mt subkeys m)),?_,?_⟩
  · change (Step.seq (fetchBoth b) _).exec u = _
    rw [Step.exec,ev,Option.bind_some]
    change (Step.seq Cursor.start _).exec v = _
    rw [Step.exec,left,Option.bind_some]
    change (Step.seq Cursor.start _).exec m = _
    rw [Step.exec,right];rfl
  · rintro (_|_)
    · exact move pub fun i mi => other i (fun hit => apart _ mi _ hit rfl)
    exact last
  · rintro (_|_)
    · exact (preserved 37 (by decide)).trans (heads false)
    exact (preserved 38 (by decide)).trans (heads true)
  intro i lo hi
  simp [t,Store.put,show i ≠ 1 by omega,show i ≠ 2 by omega,preserved i (by omega),
    u,show i ≠ 37 by omega,show i ≠ 38 by omega]

end SideQueue
end DCH.Unified.Merger.DisjointCoreWindow

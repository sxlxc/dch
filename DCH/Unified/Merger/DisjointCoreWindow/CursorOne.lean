module
public import DCH.Unified.Merger.DisjointCoreWindow.CursorRoute
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace Cursor

open FingerTree24Mut (Step)
open WindowQueue (Rows)
variable {s t : ArchivePath.State} {h g f : Heap} {z : SiteData} {zs : List SiteData}
  {p q w a b c d : Word}

def Installed (h : Heap) (z : SiteData) (w : Word) (e : Ends) :=
  ∃ p q, At h z p q w e.head e.tail e.west e.east

def one : Step 124 10 := .seq (.seq (.read 4 6 5) (decode evens)) publish

theorem one_exec (sp : Split s.heap h f) (cur : s.reg 4 = .ptr z.addr)
    (rd : At h z p q w .nil .nil .nil .nil) (nd : (keys z).Nodup) :
    ∃ t g, one.exec s = some t ∧ Split t.heap g f ∧ g.keys = h.keys ∧
      Installed g z w (ranges s (!z.polarity)) ∧
      (∀ i ∉ keys z, g.lookup i = h.lookup i) ∧ Stable s t ∧ t.reg 4 = w := by
  let u := s.put 5 z.flags
  obtain ⟨v,ev,pick⟩ := decode_exec evens u
  have st : Stable s u := fun i h => Function.update_of_ne (show i ≠ 5 by omega) ..
  have eq : u.reg 5 = z.flags := by simp [u,Store.put]
  rw [eq,opposite_flags] at pick
  have picked := pick.before (s:=s) rfl st rfl
  obtain ⟨t,g,go,part,ks,r,away,keep,next⟩ := publish_exec
    (s:=v) (picked.heap.symm ▸ sp) (picked.cur.trans cur) rd nd
  refine ⟨t,g,?_,part,ks,?_,away,?_,next⟩
  · have read : (Step.read 4 6 5).exec s = some u := by
      simp [Step.exec,cur,sp.read rd.site];rfl
    rw [one,Step.exec,Step.exec,read,Option.bind_some,ev,Option.bind_some,go]
  · rw [← picked.ports]
    exact ⟨_,_,r⟩
  exact picked.stable.trans fun i hi => keep i (by omega) (by omega) (by omega)

theorem At.move (rd : At h z p q w a b c d)
    (same : ∀ i ∈ keys z, g.lookup i = h.lookup i) : At g z p q w a b c d :=
  ⟨(same _ (by simp [keys])).trans rd.site,(same _ (by simp [keys])).trans rd.lo,
    (same _ (by simp [keys])).trans rd.hi⟩

theorem moveRows (rd : Rows h zs) (same : ∀ i ∈ zs.flatMap keys, g.lookup i = h.lookup i) :
    Rows g zs := by
  induction zs with
  | nil => trivial
  | cons z zs ih =>
    obtain ⟨⟨p,q,site,lo,hi⟩,tail⟩ := rd
    have old : At h z p q (front (zs.map SiteData.addr)) .nil .nil .nil .nil := ⟨site,lo,hi⟩
    have new_ := old.move (g:=g) fun i m => same i (List.mem_append_left _ m)
    exact ⟨⟨_,_,new_.site,new_.lo,new_.hi⟩,ih tail (fun i m => same i (List.mem_append_right _ m))⟩

def Published (table : Bool → Ends) (h : Heap) : List SiteData → Prop
  | [] => True
  | z::zs => Installed h z (front (zs.map SiteData.addr)) (table (!z.polarity)) ∧
    Published table h zs

end Cursor

end DCH.Unified.Merger.DisjointCoreWindow

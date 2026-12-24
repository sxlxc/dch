module
public import DCH.Unified.Merger.DisjointCoreWindow.SideRoute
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

open FingerTree24Mut (Step)
open Cursor (At keys Published)

variable {s t : State} {z : SiteData} {zs : List SiteData} {i : Port} {h g f : Heap}
  {p q w a b c d : Word} {table : Bool → Cursor.Ends}

theorem push_exec (sp : Split s.heap h f) (cur : s.reg i = .ptr z.addr) (big : 5 ≤ i.val)
    (rd : At h z p q w a b c d) (nd : (keys z).Nodup) :
    ∃ t g, (route i).exec s = some t ∧ Split t.heap g f ∧ g.keys = h.keys ∧
      At g (reset z) p q (s.reg (head z.polarity)) a b c d ∧
      (∀ j, j ≠ z.addr → g.lookup j = h.lookup j) ∧
      (∀ e, t.reg (head e) = if z.polarity = e then .ptr z.addr else s.reg (head e)) ∧
      ∀ j, 5 ≤ j.val → t.reg j = s.reg j := by
  obtain ⟨u,hp,keep,ev⟩ := route_exec cur (sp.read rd.site)
  let y := u.put 4 (reset z).flags
  let row := siteRow (reset z) p q a b (s.reg (head z.polarity))
  let t : State := ⟨(y.put (head z.polarity) (.ptr z.addr)).reg,s.heap.insert z.addr row⟩
  have pos : y.reg i = .ptr z.addr := by
    have ne : i ≠ 4 := by rintro rfl;exact absurd big (by decide)
    have ne' : i ≠ 3 := by rintro rfl;exact absurd big (by decide)
    simp [y,Store.put,ne,keep i ne' ne,cur]
  have flag : y.reg 4 = (reset z).flags := rfl
  have val : (reset z).flags = Word.scalar ((z.polarity.toNat + 2*z.closed.toNat : ℕ) : ℝ) := by
    simp [reset,SiteData.flags]
  have hd (e) : y.reg (head e) = s.reg (head e) := by
    cases e <;> exact keep _ (by decide) (by decide)
  have update : Function.update (Function.update (siteRow z p q a b w) 6 (reset z).flags)
      9 (s.reg (head z.polarity)) = row := by
    funext j;fin_cases j <;> rfl
  have read : y.heap.lookup z.addr = some (siteRow z p q a b w) := by
    change u.heap.lookup _ = _
    rw [hp];exact sp.read rd.site
  have live := Finmap.mem_of_lookup_eq_some rd.site
  simp [keys] at nd
  refine ⟨t,h.insert z.addr row,?_,sp.insert (sp.sep _ live) _,?_,
    ⟨Finmap.lookup_insert _,(Finmap.lookup_insert_of_ne _ (Ne.symm nd.1.1)).trans rd.lo,
      (Finmap.lookup_insert_of_ne _ (Ne.symm nd.1.2)).trans rd.hi⟩,
    fun j ne => Finmap.lookup_insert_of_ne _ ne,?_,?_⟩
  · rw [ev,putSite]
    change (Step.seqList [.write i 6 4,.write i 9 (head z.polarity),.copy i (head z.polarity)]).exec
      (u.put 4 (.scalar ((z.polarity.toNat + 2*z.closed.toNat : ℕ) : ℝ))) = _
    rw [← val]
    change (Step.seqList [.write i 6 4,.write i 9 (head z.polarity),.copy i (head z.polarity)]).exec y = _
    simp [Step.seqList,Step.exec,pos,read,flag,hd,update,Store.put]
    have eq : y.heap = s.heap := hp
    rw [eq];rfl
  · rw [keys_insert_eq,Finset.insert_eq_of_mem (Finmap.mem_keys.mpr live)]
  · intro e
    change Function.update y.reg _ _ _ = _
    cases e <;> cases z.polarity <;> simp +decide [head] at hd ⊢ <;> first | exact hd.1 | exact hd.2
  intro j hj
  have ne : j ≠ head z.polarity := by unfold head;split <;> omega
  simp [t,y,Store.put,ne,show j ≠ 4 by omega,keep j (by omega) (by omega)]

theorem move (pub : Published table h zs)
    (same : ∀ i ∈ zs.flatMap keys, g.lookup i = h.lookup i) : Published table g zs := by
  induction zs with
  | nil => trivial
  | cons z zs ih =>
    obtain ⟨⟨_,_,rd⟩,rest⟩ := pub
    exact ⟨⟨_,_,rd.move fun i m => same i (List.mem_append_left _ m)⟩,
      ih rest fun i m => same i (List.mem_append_right _ m)⟩

end SideQueue
end DCH.Unified.Merger.DisjointCoreWindow

module
public import DCH.Unified.Merger.DisjointCoreFront.AffectedExact
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DisjointCore MergerBands
open TieBookWrapper (Heap Split)
open scoped Classical

/-- Each bank holds one locator, its ten incident words and four shortcut words.
The three reads share the heap and can encounter the same shortcut. -/
def readAffectedSitesRoutine := Banks.join (Banks.join readSlots readSlots 3) readSlots 3

def threeBanks (l p r : SlotBank) := Banks.store (Banks.store l.reg p.reg l.heap).reg r.reg l.heap

def siteResults (t : Store 54 10) :=
  slotResults (fun i => t.reg (Fin.castAdd 18 (Fin.castAdd 18 i))) ++
  slotResults (fun i => t.reg (Fin.castAdd 18 (Banks.right 18 18 i))) ++
  slotResults (fun i => t.reg (Banks.right 36 18 i))

def affectedResults (t : Store 54 10) :=
  (slotResults (fun i => t.reg (Fin.castAdd 18 (Fin.castAdd 18 i)))).drop 4 ++
  (slotResults (fun i => t.reg (Fin.castAdd 18 (Banks.right 18 18 i)))).drop 4 ++
  (slotResults (fun i => t.reg (Banks.right 36 18 i))).drop 4

theorem results_eq (l p r : SlotBank) : siteResults (threeBanks l p r) =
    slotResults l.reg ++ slotResults p.reg ++ slotResults r.reg := by
  simp only [siteResults,threeBanks,Banks.left_reg,Banks.right_reg]

theorem readAffectedSitesRoutine_runs {x : Data} {h f : Heap} {r : ℕ} {k tab} (g : LiveGraph x r h k tab)
    {s p u : SlotBank} (part : Split s.heap k f) {lo v hi : Loc}
    (left : s.reg 0 = .ptr lo.addr) (pivot : p.reg 0 = .ptr v.addr)
    (right : u.reg 0 = .ptr hi.addr) (ml : lo ∈ x.all) (mp : v ∈ x.all) (mr : hi ∈ x.all) :
    ∃ t, readAffectedSitesRoutine.Runs (threeBanks s p u) t 104 s.size ∧ t.heap = s.heap ∧
      siteResults t = slotValues (tab lo) (shortcutHits x lo) ++ slotValues (tab v) (shortcutHits x v) ++
        slotValues (tab hi) (shortcutHits x hi) ∧
      ∀ i, Word.ptr i ∈ affectedResults t ↔ affected x lo i ∨ affected x v i ∨ affected x hi i := by
  have il := g.indexed ml part
  have ij := g.indexed mp part
  have ik := g.indexed mr part
  obtain ⟨l,go,lh,lv⟩ := readSlots_runs left il (shortcutRows g part ml)
  obtain ⟨m,run,mh,mv⟩ := readSlots_runs (s:=⟨p.reg,s.heap⟩) pivot ij (shortcutRows g part mp)
  obtain ⟨n,last,nh,nv⟩ := readSlots_runs (s:=⟨u.reg,s.heap⟩) right ik (shortcutRows g part mr)
  change m.heap = s.heap at mh
  change n.heap = s.heap at nh
  change readSlots.Runs _ _ _ s.size at run last
  have second : readSlots.Runs ⟨p.reg,l.heap⟩ m 34 s.size := by rw [lh];exact run
  have pair := Banks.runs 3 go second
  have third : readSlots.Runs ⟨u.reg,m.heap⟩ n 34 s.size := by rw [mh];exact last
  have all := Banks.runs 3 pair third
  rw [max_self,max_self] at all
  refine ⟨_,all,nh,?_,?_⟩
  · simp only [siteResults,Banks.left_reg,Banks.right_reg,lv,mv,nv]
  intro i
  simp only [affectedResults,Banks.left_reg,Banks.right_reg,lv,mv,nv,List.mem_append,
    slot_exact g ml,slot_exact g mp,slot_exact g mr,or_assoc]

end DCH.Unified.Merger.DisjointCoreFront

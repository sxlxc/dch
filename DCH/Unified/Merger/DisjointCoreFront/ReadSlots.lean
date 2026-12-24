module
public import DCH.Unified.Merger.DisjointCoreFront.ReadDamage
public import DCH.Unified.Merger.MergerBands.Banks
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DisjointCore
open DCH.Unified.JoinDelete (optPtr)
open TieBookWrapper (Heap Split)
open FingerTree24Mut (Step)
open scoped Classical

def ShortcutRows (h : Heap) (w : Option ℕ) (a : HitSites) :=
  match w with
  | none => a = noHits
  | some i => ∃ r, h.lookup i = some r ∧ r 3 = optPtr (a 0) ∧ r 4 = optPtr (a 1) ∧
      r 5 = optPtr (a 2) ∧ r 6 = optPtr (a 3)

def shortcutHits (x : Data) (v : Loc) : HitSites :=
  (((x.cuts v.side).find? fun c => some c.addr == v.shortcut).map Cut.hitSites).getD noHits

theorem shortcutRows {x : Data} {v : Loc} {r : ℕ} {h f g : Heap}
    {k tab} (live : LiveGraph x r h k tab) (part : Split g k f) (mem : v ∈ x.all) :
    ShortcutRows g v.shortcut (shortcutHits x v) := by
  unfold shortcutHits ShortcutRows
  cases e : (x.cuts v.side).find? (fun c => some c.addr == v.shortcut) with
  | none =>
    cases p : v.shortcut with
    | none => rfl
    | some i =>
      obtain ⟨c,m,rfl⟩ := List.mem_map.mp (live.graph.shortcut v mem i p)
      have no := List.find?_eq_none.mp e c m
      simp [p] at no
  | some c =>
    have yes := List.find?_some e
    have eq := beq_iff_eq.mp yes
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some e)
    rw [← eq]
    have rd := ((live.graph.lanes v.side).cut _ hi).2.2
    have keep := live.placed.keep _ (Finmap.mem_of_lookup_eq_some rd)
    refine ⟨_,part.read ((keep ?_).trans rd),rfl,rfl,rfl,rfl⟩
    intro w n
    have nd := live.graph.unique
    simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
    have m := List.getElem_mem hi
    have sub : x.cuts v.side ⊆ x.cuts false ++ x.cuts true := by
      cases v.side
      · exact List.subset_append_left ..
      exact List.subset_append_right ..
    have off := nd.2.1.2.2
    have k := List.mem_toFinset.mp n
    exact ⟨(off _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem k))) _
      (List.mem_flatMap.mpr ⟨_,sub m,List.mem_cons_self⟩)).symm,
      (off _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem k))) _
      (List.mem_flatMap.mpr ⟨_,sub m,List.mem_cons_self⟩)).symm⟩

abbrev SlotBank := Store 18 10

def readFour : Step 18 10 := .ifEq 2 3
  (.seqList [.clear 14,.clear 15,.clear 16,.clear 17])
  (.seqList [.read 2 3 14,.read 2 4 15,.read 2 5 16,.read 2 6 17])

def putFour (s : SlotBank) (a : HitSites) :=
  (((s.put 14 (optPtr (a 0))).put 15 (optPtr (a 1))).put 16 (optPtr (a 2))).put 17 (optPtr (a 3))

theorem readFour_exec {s : SlotBank} {w : Option ℕ} {a : HitSites}
    (ptr : s.reg 2 = optPtr w) (nil : s.reg 3 = .nil) (rows : ShortcutRows s.heap w a) :
    readFour.exec s = some (putFour s a) := by
  cases w with
  | none =>
    change a = noHits at rows
    subst a
    simp [readFour,Step.exec,Step.seqList,ptr,nil,putFour,noHits,optPtr]
  | some i =>
    obtain ⟨r,lk,a,b,c,d⟩ := rows
    simp +decide [readFour,Step.exec,Step.seqList,ptr,nil,Store.put,lk,a,b,c,d,putFour,optPtr]

def readTen : Step 18 10 := .seqList [
  .read 1 0 4,.read 1 1 5,.read 1 2 6,.read 1 3 7,.read 1 4 8,
  .read 1 5 9,.read 1 6 10,.read 1 7 11,.read 1 8 12,.read 1 9 13]

def openSlots : Step 18 10 := .seqList [.read 0 6 1,.read 0 7 2,.clear 3]
def readSlots := (Step.seq openSlots (.seq readTen readFour)).toRoutine 3

def slotResults (r : Fin 18 → Word) :=
  [r 4,r 5,r 6,r 7,r 8,r 9,r 10,r 11,r 12,r 13,r 14,r 15,r 16,r 17]

def slotValues (i : IncidentRec) (a : HitSites) :=
  [i.contactLeft,i.contactRight,i.sourceLeft,i.sourceRight,i.originLeftSite,i.originRightSite,
   i.hitSites 0,i.hitSites 1,i.hitSites 2,i.hitSites 3,a 0,a 1,a 2,a 3].map optPtr

theorem readSlots_runs {s : SlotBank} {v : Loc} {i : IncidentRec} {a : HitSites}
    (cur : s.reg 0 = .ptr v.addr) (inc : IndexedLoc s.heap v i)
    (cut : ShortcutRows s.heap v.shortcut a) :
    ∃ t, readSlots.Runs s t 34 s.size ∧ t.heap = s.heap ∧ slotResults t.reg = slotValues i a := by
  obtain ⟨r,lk,at_,sc⟩ := inc.loc
  let y := ((s.put 1 (.ptr i.addr)).put 2 (optPtr v.shortcut)).put 3 .nil
  let row := incidentRow i
  let z := ((((y.put 4 (row 0)).put 5 (row 1)).put 6 (row 2)).put 7 (row 3)).put 8 (row 4)
  let u := ((((z.put 9 (row 5)).put 10 (row 6)).put 11 (row 7)).put 12 (row 8)).put 13 (row 9)
  have one : openSlots.exec s = some y := by
    simp +decide [openSlots,Step.seqList,Step.exec,Store.put,cur,lk,at_,sc,y]
  have two : readTen.exec y = some u := by
    simp +decide [readTen,Step.seqList,Step.exec,Store.put,inc.record,u,z,y,row]
  have run : (Step.seq openSlots (.seq readTen readFour)).exec s = some (putFour u a) := by
    rw [Step.exec,one,Option.bind_some,Step.exec,two,Option.bind_some]
    exact readFour_exec (s:=u) rfl rfl cut
  exact ⟨_,(Step.sound _ _ run).1,rfl,rfl⟩

end DCH.Unified.Merger.DisjointCoreFront

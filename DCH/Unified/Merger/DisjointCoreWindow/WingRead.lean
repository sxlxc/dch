module
public import DCH.Unified.Merger.DisjointCoreWindow.WingProbe
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open FingerTree24Mut (Step)
open MergerBands

def readWing (east : Bool) := (Step.seq openSlots
  (.seq (guardProbe east) (.seq readTen readFour))).toRoutine 3

def wingHits (x : Data) (east : Bool) (v : Loc) := cutSlots (wingCut x east v)

variable {x : Data} {r : ℕ} {h g f : Heap} {tab : IncidentTable}
  {d : Bool} {v lo p hi : Loc} {s : SlotBank}

theorem wingRows (live : LiveGraph x r h g tab) (sp : Split s.heap g f)
    (mv : v ∈ x.lane d) (east : Bool) :
    ShortcutRows s.heap ((wingCut x east v).map Cut.addr) (wingHits x east v) := by
  unfold wingHits cutSlots
  cases e : wingCut x east v with
  | none => rfl
  | some c =>
    obtain ⟨_,_,lk⟩ := live_cut_row live sp (wing_mem live.graph mv east (c:=c) e)
    exact ⟨_,lk,rfl,rfl,rfl,rfl⟩

theorem readWing_runs (live : LiveGraph x r h g tab) (sp : Split s.heap g f)
    (mv : v ∈ x.lane d) (east : Bool) (cur : s.reg 0 = .ptr v.addr) :
    ∃ t, (readWing east).Runs s t 68 s.size ∧ t.heap = s.heap ∧
      slotResults t.reg = slotValues (tab v) (wingHits x east v) := by
  have inc := live.indexed (inAll mv) sp
  obtain ⟨r,lk,at_,sc⟩ := inc.loc
  let y := ((s.put 1 (.ptr (tab v).addr)).put 2 (optPtr v.shortcut)).put 3 .nil
  have one : openSlots.exec s = some y := by
    simp +decide [openSlots,Step.seqList,Step.exec,Store.put,cur,lk,at_,sc,y]
  obtain ⟨w,probe,hp,_,addr,cut,nil⟩ := guardProbe_exec (s:=y) live sp mv east cur rfl rfl
  let row := incidentRow (tab v)
  let z := ((((w.put 4 (row 0)).put 5 (row 1)).put 6 (row 2)).put 7 (row 3)).put 8 (row 4)
  let u := ((((z.put 9 (row 5)).put 10 (row 6)).put 11 (row 7)).put 12 (row 8)).put 13 (row 9)
  change w.reg 1 = .ptr (tab v).addr at addr
  change w.heap = s.heap at hp
  have two : readTen.exec w = some u := by
    simp +decide [readTen,Step.seqList,Step.exec,Store.put,addr,hp,inc.record,u,z,row]
  have whole : (Step.seq openSlots (.seq (guardProbe east) (.seq readTen readFour))).exec s =
      some (putFour u (wingHits x east v)) := by
    rw [Step.exec,one,Option.bind_some,Step.exec,probe,Option.bind_some,Step.exec,two,Option.bind_some]
    exact readFour_exec (s:=u) cut nil (wingRows live (s:=u) (by change Split w.heap _ _;rwa [hp]) mv east)
  refine ⟨_,(Step.sound _ _ whole).1.mono ?_ ?_,hp,rfl⟩
  · cases east <;> decide
  cases east <;> exact le_rfl

def guardBank := Banks.join (Banks.join (readWing false) readSlots 3) (readWing true) 3

theorem guardBank_runs (live : LiveGraph x r h g tab) (sp : Split s.heap g f)
    {m w : SlotBank} (l : s.reg 0 = .ptr lo.addr) (c : m.reg 0 = .ptr p.addr)
    (u : w.reg 0 = .ptr hi.addr) (ml : lo ∈ x.lane d) (mp : p ∈ x.all) (mh : hi ∈ x.lane d) :
    ∃ t, guardBank.Runs (threeBanks s m w) t 172 s.size ∧ t.heap = s.heap ∧
      siteResults t = slotValues (tab lo) (wingHits x false lo) ++
        slotValues (tab p) (shortcutHits x p) ++ slotValues (tab hi) (wingHits x true hi) := by
  obtain ⟨a,go,lh,lv⟩ := readWing_runs live sp ml false l
  obtain ⟨b,run,bh,bv⟩ := readSlots_runs (s:=⟨m.reg,a.heap⟩) c
    (live.indexed mp (f:=f) (by rw [lh];exact sp))
    (shortcutRows live (f:=f) (by rw [lh];exact sp) mp)
  change b.heap = a.heap at bh
  obtain ⟨z,last,zh,zv⟩ := readWing_runs (s:=⟨w.reg,b.heap⟩) live
    (f:=f) (by change Split b.heap _ _;rw [bh,lh];exact sp) mh true u
  have call := Banks.runs 3 (Banks.runs 3 go run) last
  change z.heap = b.heap at zh
  have sa : a.size = s.size := congrArg (fun q : Heap => q.keys.card) lh
  have sb : b.size = a.size := congrArg (fun q : Heap => q.keys.card) bh
  refine ⟨_,call.mono le_rfl (max_le (max_le le_rfl sa.le) (sb.trans sa).le),
    zh.trans (bh.trans lh),?_⟩
  simp only [siteResults,Banks.left_reg,Banks.right_reg,lv,bv,zv]

end DCH.Unified.Merger.DisjointCoreWindow

module

public import DCH.Unified.Merger.SmallSideMerger.Survivors
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SmallSideMerger
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine
open FingerTree24Mut (Step)
open scoped Classical


/-- During conversion the caller supplies the old visible set as membership
bits on the base records. A nil field two means absent. The pass is read-only
on the entire caller frame, including the marks. -/
def VisibleSet (d : Directory) (frame : Rows 10) (I J : Inputs) :=
  ∀ p ∈ J.points, ∃ r, frame.lookup (d.base p) = some r ∧
    (r 2 = .nil ↔ p ∉ I.visible)

def Marked (h : Rows 10) (I : Inputs) (c : Cell) :=
  ∃ r, h.lookup c.base = some r ∧ (r 2 = .nil ↔ c.point ∉ I.visible)

theorem move_packet {d : Directory} {loc : LocatorTable} {h g : Rows 10}
    {w : Word} {ps : List Point} {ads : List ℕ} (pkt : ReportPacket10 d h loc w ps ads)
    (same : ∀ i ∈ ads, g.lookup i = h.lookup i) : ReportPacket10 d g loc w ps ads := by
  induction ps generalizing w ads with
  | nil => cases ads <;> exact pkt
  | cons p ps ih =>
    cases ads with
    | nil => contradiction
    | cons i ads =>
      obtain ⟨cur,r,lk,b,n,tl⟩ := pkt
      exact ⟨cur,r,(same i List.mem_cons_self).trans lk,b,n,ih tl (fun _ m => same _ (.tail _ m))⟩

structure Acc (d : Directory) (loc : LocatorTable) (base : Rows 10) (s : Mem)
    (rows : Rows 10) (ps : List Point) (ads : List ℕ) : Prop where
  heap : s.heap = rows ∪ base
  sep : rows.Disjoint base
  keys : rows.keys = ads.toFinset
  nd : ads.Nodup
  packet : ReportPacket10 d rows loc (s.reg 1) ps ads

def collect : Step 16 10 := .seqList [.read 11 0 2,.read 2 2 3,
  .ifEq 3 8 (.seqList [.alloc 7,.write 7 0 2,.write 7 1 1,.write 7 3 11,.copy 7 1]) .skip,
  .read 11 4 11]

def addPoint (I : Inputs) (c : Cell) (ps : List Point) :=
  if c.point ∈ I.visible then ps else c.point :: ps

variable {s : Mem} {d : Directory} {loc : LocatorTable} {base rows : Rows 10} {ps : List Point}
    {ads : List ℕ} {I : Inputs} {c : Cell} {r : Row}

theorem collect_runs (a : Acc d loc base s rows ps ads)
    (cur : s.reg 11 = .ptr c.addr) (nil : s.reg 8 = .nil)
    (lk : base.lookup c.addr = some r) (b : r 0 = .ptr c.base)
    (mask : Marked base I c) (based : c.base = d.base c.point)
    (named : c.point ∉ I.visible → c.addr = loc.locate c.point) :
    ∃ t out is, (collect.toRoutine 8).Runs s t 16 (s.size+1) ∧
      Acc d loc base t out (addPoint I c ps) is ∧
      t.reg 11 = r 4 ∧ t.reg 8 = .nil ∧ t.reg 9 = s.reg 9 := by
  obtain ⟨v,l,flag⟩ := mask
  have rd : s.heap.lookup c.addr = some r := a.heap ▸ under a.sep lk
  have rb : s.heap.lookup c.base = some v := a.heap ▸ under a.sep l
  let u := (s.put 2 (.ptr c.base)).put 3 (v 2)
  by_cases m : c.point ∈ I.visible
  · have off : v 2 ≠ .nil := fun e => flag.mp e m
    let t := u.put 11 (r 4)
    have ev : collect.exec s = some t := by
      simp +decide [collect,Step.exec,Step.seqList,t,u,Store.put,cur,rd,b,rb,nil,off]
    rw [addPoint,ite_eq_left m]
    refine ⟨t,rows,ads,(Step.sound _ _ ev).1,⟨a.heap,a.sep,a.keys,a.nd,?_⟩,
      by simp +decide [t,u,Store.put,nil]⟩
    simpa +decide [t,u,Store.put] using a.packet
  let j := s.heap.keys.sup Nat.succ
  let z := reportRow c.base c.addr (s.reg 1)
  let t : Mem := ⟨(((u.put 7 (.ptr j)).put 1 (.ptr j)).put 11 (r 4)).reg,s.heap.insert j z⟩
  have no : j ∉ s.heap := fresh_notMem_heap _
  have ne : c.addr ≠ j := fun e => no (e ▸ Finmap.mem_iff.mpr ⟨_,rd⟩)
  have ev : collect.exec s = some t := by
    simp +decide [collect,Step.exec,Step.seqList,t,u,Store.put,cur,rd,b,rb,nil,
      flag.mpr m,← show j = s.heap.keys.sup Nat.succ from rfl,Finmap.lookup_insert_of_ne _ ne,
      z,reportRow]
  rw [a.heap,Finmap.mem_union,not_or] at no
  have fresh : j ∉ ads := by rw [← List.mem_toFinset,← a.keys,Finmap.mem_keys];exact no.1
  rw [addPoint,ite_eq_right m]
  refine ⟨t,rows.insert j z,j::ads,(Step.sound _ _ ev).1,⟨?_,rows_disjoint_insert_left a.sep no.2,
    by rw [keys_insert_eq,a.keys,List.toFinset_cons],List.nodup_cons.mpr ⟨fresh,a.nd⟩,?_⟩,
    by simp +decide [t,u,Store.put,nil]⟩
  · change s.heap.insert j z = _
    rw [a.heap,rows_insert_union no.2]
  refine ⟨by simp +decide [t,Store.put],_,Finmap.lookup_insert _,
    by simp [z,reportRow,based],by simp [z,reportRow,named m],?_⟩
  rw [show z 1 = s.reg 1 by simp [z,reportRow]]
  exact move_packet a.packet fun _ hit => Finmap.lookup_insert_of_ne _ (fun e => fresh (e ▸ hit))

end DCH.Unified.Merger.SmallSideMerger

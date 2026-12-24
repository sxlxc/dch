module

public import DCH.Unified.Merger.DirectLinks.Suffix
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

/-- The dispatch reads only the packet head. For a legal retained edit,
the packet is necessarily the singleton containing the removed point. -/
def directSpliceRoutine (side : Bool) : Code :=
  .seq 8 dispatchRoutine (ifEq 0 2 (Routine.skip regs 10)
    (.seq 8 (changeCode side) (Repair.finish side)))

def LocalEdit (d : Directory) (dir : ℕ) (I : Inputs) (loc : LocatorTable) (side : Bool)
    (p : Point) (L : List Point) (h f : Rows 10) (packet : Word) (t : State) :=
  ∃ u g live cs ls bs rs, Spliced d dir I loc side p L h f packet u ∧
    Facts d I loc side p L h f u live cs ls bs rs ∧
    (∃ root, ∃ a : Site, a.point = p ∧ fieldAt h a.addr 5 = .ptr a.node ∧
      fieldAt h a.addr 6 = .ptr a.leaf ∧ Window h (loc.locate p) root packet a ls rs u) ∧
    Repair.Repaired u t live.keys cs bs (p ∈ I.side (!side)) ∧
    t.heap = g ∪ f ∧ g.Disjoint f ∧ g.keys.card + 3 = h.keys.card + 3*L.length ∧
    Stable d I (I.replace side p L) loc g

def SpliceResult (d : Directory) (dir : ℕ) (I : Inputs) (loc : LocatorTable) (phi : ℕ)
    (side : Bool) (p : Point) (L : List Point) (h f : Rows 10) (packet : Word) (t : State) :=
  let J := I.replace side p L
  (p ∈ L ∧ I = J ∧ t.heap = h ∪ f ∧ DirectLocatorInv d dir J loc phi h ∧
    ReportPacket10 d t.heap loc (t.reg 0) (I.report J) []) ∨
  (p ∉ L ∧ p ∉ J.side side ∧ LocalEdit d dir I loc side p L h f packet t)

variable {d d' : Directory} {dir phi : ℕ} {I : Inputs} {loc : LocatorTable}
    {side : Bool} {p : Point} {L : List Point} {s : State}
    {h f : Rows 10} {ads : List ℕ}

theorem directSpliceRoutine_runs (rep : DirectLocatorInv d dir I loc phi h)
    (same : ∀ q ∈ I.points, d'.base q = d.base q) (edit : LegalReplace I side p L)
    (heap : s.heap = h ∪ f) (sep : h.Disjoint f)
    (stored : DirStored10 d' f (I.points ∪ L.toFinset))
    (top : s.reg 9 = .ptr dir) (cur : s.reg 0 = .ptr (loc.locate p))
    (pkt : Packet10 d' f (s.reg 1) L ads) :
    ∃ t work, (directSpliceRoutine side).Runs s t work (s.size+3*L.length) ∧
      t.reg 9 = .ptr dir ∧ SpliceResult d' dir I loc phi side p L h f (s.reg 1) t ∧
      (p ∈ L → work ≤ 11) ∧ work ≤ 241 * (1+L.length) := by
  obtain ⟨u,go,hu,root,packet,kind⟩ := dispatch_runs rep same edit heap sep stored top cur pkt
  have sz := go.output_size
  have initial := rep.rep_congr_dir same
  rcases kind with ⟨m,nil,zero,fixed⟩ | ⟨gone,flag,ptr⟩
  · have halt := ifEq_true (Q:=Routine.seq 8 (changeCode side) (Repair.finish side))
        (zero.trans nil.symm) (Routine.skip_runs u)
    refine ⟨u,11,(Routine.seq_runs 8 go halt).mono le_rfl (by omega),root,
      .inl ⟨m,fixed.symm,hu.trans heap,fixed.symm ▸ initial,?_⟩,fun _ => le_rfl,by omega⟩
    rw [fixed,show I.report I = [] by simp [Inputs.report,List.filter_eq_nil_iff]]
    exact zero
  have atp := ptr.trans cur
  have ne : u.reg 0 ≠ u.reg 2 := by simp [atp,flag]
  obtain ⟨v,run,top',post⟩ := change_runs initial edit (hu.trans heap) sep stored root atp
    (packet.symm ▸ pkt)
  rw [packet] at post
  obtain ⟨live,cs,ls,bs,rs,facts,win⟩ := post.account initial edit gone
  obtain ⟨t,g,finish,out,dis,count,stable,r⟩ := Repair.finish_runs facts
  have trace := Routine.seq_runs 8 go
    (ifEq_false (P:=Routine.skip regs 10) ne (Routine.seq_runs 8 run finish))
  have sv := run.output_size
  exact ⟨t,_,trace.mono le_rfl (by omega),r.1.top.trans top',
    .inr ⟨gone,Tie.erased rep.legal edit gone,v,g,live,cs,ls,bs,rs,post,facts,win,r,out,dis,count,stable⟩,
    fun m => (gone m).elim,by omega⟩

theorem SpliceResult.surviving {packet : Word} (post : SpliceResult d dir I loc phi side p L h f packet s) :
    ∃ loc' : LocatorTable, ∀ q ∈ I.visible, q ∈ (I.replace side p L).visible →
      loc'.locate q = loc.locate q ∧
      ∃ r, s.heap.lookup (loc'.locate q) = some r ∧ r 0 = .ptr (d.base q) := by
  refine ⟨loc,fun q m n => ⟨rfl,?_⟩⟩
  rcases post with ⟨_,_,heap,rep,_⟩|⟨_,_,_,_,_,_,_,_,_,_,_,_,_,heap,_,_,stable⟩
  · obtain ⟨r,lk,b⟩ := rep.locator_base _ n
    exact ⟨r,by rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some lk),lk],b⟩
  obtain ⟨r,lk,b⟩ := stable _ m n
  exact ⟨r,by rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some lk),lk],b⟩

end DCH.Unified.Merger.DirectLinks

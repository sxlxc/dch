module
public import DCH.Unified.Merger.DisjointCoreCreate.SiteStack
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open TieBookWrapper (Split emptySep)
namespace Archive

structure ChainAt (f h : Heap) (w : Word) (ss : List SiteData) : Prop where
  parts : ∃ k, Split h k f ∧ Stack k .nil ss
  cur : w = top ss

variable {f g h k : Heap} {s : Wide} {ss : List SiteData} {w : Word} {z : SiteData}
  {a b : EndSpec} {r : ℝ} {vs : List Loc}

theorem ChainAt.start (f : Heap) : ChainAt f f .nil [] :=
  ⟨⟨∅,⟨Finmap.empty_union.symm,emptySep _⟩,.nil _⟩,rfl⟩

theorem ChainAt.head (p : ChainAt f h w ss) : SiteHead h (optPtr (firstId ss)) := by
  obtain ⟨_,sp,stack⟩ := p.parts
  exact stack.head sp

theorem ChainAt.extend (p : ChainAt f h w ss) (e : Push h g (firstId ss) z) :
    ChainAt f g (.ptr z.addr) (z::ss) := by
  obtain ⟨k,sp,stack⟩ := p.parts
  obtain ⟨u,block,fresh,q⟩ := e.parts
  have head : SiteHead k (optPtr (firstId ss)) :=
    stack.head (f:=∅) ⟨Finmap.union_empty.symm,rows_disjoint_comm (emptySep _)⟩
  obtain ⟨fr,nf⟩ := sp.fresh fresh
  have old := sp.poke (head_mem head) 0 (.ptr z.addr)
  have newer := old.insert nf (siteRow z .nil (top ss))
  change Split g u ((updField h (firstId ss) 0 (.ptr z.addr)).insert z.addr
    (siteRow z .nil (top ss))) at q
  rw [newer.eq] at q
  obtain ⟨d,away⟩ := rows_disjoint_union_right.mp q.sep
  exact ⟨⟨_,⟨q.eq.trans Finmap.union_assoc.symm,rows_disjoint_union_left.mpr ⟨away,newer.sep⟩⟩,
    .cons block (stack.relink _) (by simpa [← Finmap.mem_keys] using fr) d⟩,rfl⟩

theorem ChainAt.retire (p : ChainAt f s.heap (s.reg 0) ss) :
    ∃ t, Bridge.retire.Runs s t (sites.rate*(1+(ss.flatMap SiteData.ids).length)) s.size ∧
      t.heap = f := by
  obtain ⟨k,sp,stack⟩ := p.parts
  obtain ⟨t,go,out⟩ := Bridge.retire_runs (s:=s) sp (by rw [p.cur];exact stack.own)
  rw [stack.inv.count] at go
  exact ⟨_,go,out⟩

theorem prepend_runs (side : Bool) (params : Parameters s a b)
    (path : Payload.Path s.heap (s.reg 20) (s.reg 19) vs)
    (rad : s.reg 21 = .scalar r) (ord : (vs.map (Payload.key r)).Pairwise (· < ·))
    (p : ChainAt f s.heap (s.reg 34) ss) :
    ∃ t, ∃ z : SiteData, (makeSite side a.kind b.kind).Runs s t
      ((treeRate+78)*(1+vs.length)+109) (s.size+2*vs.length+7) ∧
      ChainAt f t.heap (t.reg 0) (z::ss) ∧ z.inner = vs ∧ z.polarity = side ∧
      Inserted s.heap t.heap (firstId ss) z a b r := by
  obtain ⟨t,z,go,top_,e,k,ins⟩ := makeSite_runs side params path rad ord p.cur p.head
  exact ⟨_,_,go,top_.symm ▸ p.extend (ins.push p.head),e,k,ins⟩

end Archive
end DCH.Unified.Merger.DisjointCoreCreate

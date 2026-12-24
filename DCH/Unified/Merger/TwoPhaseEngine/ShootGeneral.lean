module
public import DCH.Unified.Merger.TwoPhaseEngine.ContinueRay
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

open ColumnRay CertRefine SymbolicApply DisjointCoreCreate.Anchors
open DisjointCoreTwoPhase.Scan
namespace Wing

open FingerTree24Mut
variable {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}
  {x : Data} {f h g : Heap} {sd back : Bool} {τ : Params} {j : ColumnRay.Shot}
  {cur : Word} {s : State}

variable {a b : ColumnRay.Shot} {v : ColumnRay.Window} {east : Bool}
  {ls rs : List Loc} {lo hi : Line}

/-- Shortcuts are sampled from the covered locator next to each tip.
The two scans have disjoint exterior windows, even for a one-locator gap. -/
def shootGeneral (east : Bool) : Machine :=
  .seq (port 27) ((selectTips east).toRoutine (port 27))
    (.seq (port 27) (selectStarts.toRoutine (port 27)) Exact.bothAt)

structure GeneralPair (x : Data) (sd : Bool) (τ : Params) (f h : Heap)
    (c : PointCertificate S T G) (a b : ColumnRay.Shot) (v : ColumnRay.Window)
    (ls rs : List Loc) (lo hi : Line) : Prop where
  inc : Seed.Contains f h
  sorted : v.all.Pairwise (Scan.Before τ)
  left : Setup x sd τ f c a true
  right : Setup x sd τ f c b false
  fst : Present h a true
  snd : Present h b false
  sep : (a.cells true).Disjoint (b.cells false)
  lc : Backlink h v.l
  rc : Backlink h v.r
  paths : ∃ p q, Starts h v.l v.r p q ∧ Route x sd τ f c a true p v.left ls lo ∧
      Route x sd τ f c b false q v.right rs hi

theorem shootGeneral_runs (o : GeneralPair x sd τ f s.heap c a b v ls rs lo hi)
    (ha : bankRegs s 10 = .ptr a.site.addr) (hb : bankRegs s 11 = .ptr b.site.addr)
    (pa : bankRegs s (if east then 13 else 12) = .ptr v.l.cache)
    (pb : bankRegs s (if east then 12 else 13) = .ptr v.r.cache) :
    ∃ t k mid, (shootGeneral east).Runs s t k s.size ∧
      Hardware.Audited (shootGeneral east) s t k s.size ∧
      Changes (a.cells true) s.heap mid ∧ Changes (b.cells false) mid t.heap ∧
      (∀ i, i ∈ t.heap ↔ i ∈ s.heap) ∧ Seed.Contains f t.heap ∧
      ColumnRay.Done x sd τ c a true t.heap ∧ ColumnRay.Done x sd τ c b false t.heap ∧
      t.heap.lookup a.line.addr = some (lineRow lo) ∧ t.heap.lookup b.line.addr = some (lineRow hi) ∧
      k ≤ 198 + C_slice * (ls.length + rs.length + 8) ∧ ls.Disjoint rs := by
  obtain ⟨p,q,start,l,r⟩ := o.paths
  obtain ⟨y,prep,hp,la,ra⟩ := selectCaches_runs o.lc o.rc ha hb pa pb
  obtain ⟨z,sel,hz,pl,qr,_⟩ := selectStarts_runs (hp.symm ▸ start) la ra
  have eq := hz.trans hp
  obtain ⟨u,k,one,ku,cu,left,wl,_,cl⟩ := l.run o.left (eq.symm ▸ o.fst) (eq.symm ▸ o.inc) pl
  have rb : Exact.Target u b false q := by rw [Exact.Target,bank_keep ku];exact qr
  rw [eq] at cu
  obtain ⟨t,j,two,_,ct,right,wr,_,cr⟩ := r.run o.right
    (o.snd.keep cu o.sep.symm) (cu.contains o.inc o.left.off) rb
  have pair := (Routine.seq_runs (port 27) one two).mono le_rfl (max_le le_rfl one.output_size)
  have step := (Routine.seq_runs (port 27) sel pair).mono le_rfl (max_le le_rfl sel.output_size)
  have call := (Routine.seq_runs (port 27) prep step).mono le_rfl (max_le le_rfl prep.output_size)
  refine ⟨_,_,_,call,Hardware.audited call,cu,ct,fun i => (ct.mem i).trans (cu.mem i),
    ct.contains (cu.contains o.inc o.left.off) o.right.off,left.keep ct o.sep,right,?_,wr,?_,?_⟩
  · exact (ct.read (o.sep (show a.line.addr ∈ a.cells true by simp [Shot.cells]))).trans wl
  · simp only [Nat.mul_add] at cl cr ⊢
    omega
  intro w m n
  have ord := (List.pairwise_append.mp o.sorted).2.2
  exact (lt_irrefl _) (ord w (touched_sublist.subset (charged_strict (l.1.subset m)).1)
    w (touched_sublist.subset (charged_strict (r.1.subset n)).1))

end Wing
end DCH.Unified.Merger.TwoPhaseEngine

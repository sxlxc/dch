module
public import DCH.Unified.Merger.TwoPhaseEngine.FullRay
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Wing
open PointerMachine DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay CertRefine PerturbCmp FingerTree24Mut
open TieBookWrapper (Heap)
open scoped Classical

variable {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}
  {x : Data} {f h : Heap} {sd east : Bool} {τ : Params} {a b : ColumnRay.Shot}
  {s : State} {v : ColumnRay.Window} {ls rs : List Loc} {lo hi : Line}

structure ThroughPair (x : Data) (sd : Bool) (τ : Params) (f h : Heap)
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
  west : a.stop = a.l
  east : b.stop = b.r
  paths : ∃ p q, Starts h v.l v.r p q ∧ Route x sd τ f c (full a) true p v.left ls lo ∧
      Route x sd τ f c (full b) false q v.right rs hi

def shootGuarded (east : Bool) : Machine :=
  .seq (port 27) ((selectTips east).toRoutine (port 27))
    (.seq (port 27) (remember.toRoutine (port 27))
      (.seq (port 27) (selectStarts.toRoutine (port 27))
        (.seq (port 27) (fullRay true) (fullRay false))))

structure Guards (h : Heap) (a b : ColumnRay.Shot) (v : ColumnRay.Window) : Prop where
  west : field h a.site.addr 7 = a.l
  right : field h a.site.addr 8 = .ptr v.r.addr
  left : field h b.site.addr 7 = .ptr v.l.addr
  east : field h b.site.addr 8 = b.r

theorem shootGuarded_runs (o : ThroughPair x sd τ f s.heap c a b v ls rs lo hi)
    (ha : bankRegs s 10 = .ptr a.site.addr) (hb : bankRegs s 11 = .ptr b.site.addr)
    (pa : bankRegs s (if east then 13 else 12) = .ptr v.l.cache)
    (pb : bankRegs s (if east then 12 else 13) = .ptr v.r.cache) :
    ∃ t k mid, (shootGuarded east).Runs s t k s.size ∧
      Hardware.Audited (shootGuarded east) s t k s.size ∧
      Changes (a.cells true) s.heap mid ∧ Changes (b.cells false) mid t.heap ∧
      (∀ i, i ∈ t.heap ↔ i ∈ s.heap) ∧ Seed.Contains f t.heap ∧
      ColumnRay.Done x sd τ c a true t.heap ∧ ColumnRay.Done x sd τ c b false t.heap ∧
      Guards t.heap a b v ∧ t.heap.lookup a.line.addr = some (lineRow lo) ∧
      t.heap.lookup b.line.addr = some (lineRow hi) ∧
      k ≤ 230 + C_slice * (ls.length + rs.length + 8) := by
  obtain ⟨p,q,start,l,r⟩ := o.paths
  obtain ⟨y,prep,hp,la,ra⟩ := selectCaches_runs o.lc o.rc ha hb pa pb
  obtain ⟨d,save,hd,dl,dr,left,right⟩ := remember_runs la ra
  obtain ⟨z,sel,hz,pl,qr,kept⟩ := selectStarts_runs ((hd.trans hp).symm ▸ start) dl dr
  have eq := hz.trans (hd.trans hp)
  obtain ⟨u,k,one,ku,cu,doneL,west,gr,wl,cl⟩ := l.full_runs o.left (eq.symm ▸ o.fst)
    (eq.symm ▸ o.inc) o.west pl ((kept 17 (by decide)).trans right)
  have rb : Exact.Target u b false q := by rw [Exact.Target,bank_keep ku];exact qr
  rw [eq] at cu
  obtain ⟨t,j,two,_,ct,doneR,gl,far,wr,cr⟩ := r.full_runs o.right
    (o.snd.keep cu o.sep.symm) (cu.contains o.inc o.left.off) o.east rb
    ((congrFun (bank_keep ku) 16).trans ((kept 16 (by decide)).trans left))
  have pair := (Routine.seq_runs (port 27) one two).mono le_rfl (max_le le_rfl one.output_size)
  have step := (Routine.seq_runs (port 27) sel pair).mono le_rfl (max_le le_rfl sel.output_size)
  have body := (Routine.seq_runs (port 27) save step).mono le_rfl (max_le le_rfl save.output_size)
  have call := (Routine.seq_runs (port 27) prep body).mono le_rfl (max_le le_rfl prep.output_size)
  have same := ct.read (o.sep (show a.site.addr ∈ a.cells true by simp [Shot.cells]))
  refine ⟨_,_,_,call,Hardware.audited call,cu,ct,fun i => (ct.mem i).trans (cu.mem i),
    ct.contains (cu.contains o.inc o.left.off) o.right.off,doneL.keep ct o.sep,doneR,
    ⟨?_,?_,gl,far⟩,?_,wr,?_⟩
  · rw [field,same];exact west
  · rw [field,same];exact gr
  · exact (ct.read (o.sep (show a.line.addr ∈ a.cells true by simp [Shot.cells]))).trans wl
  simp only [Nat.mul_add] at cl cr ⊢
  omega

end DCH.Unified.Merger.TwoPhaseEngine.Wing

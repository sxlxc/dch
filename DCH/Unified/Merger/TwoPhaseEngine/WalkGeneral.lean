module
public import DCH.Unified.Merger.TwoPhaseEngine.ShootCovered
public import DCH.Unified.Merger.TwoPhaseEngine.DirectBracket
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
  {ls rs : List Loc} {lo hi : Line} {loc : Point → Loc} {w : Loc} {start : Point} {n : ℕ}

def walkAndShootGeneral (east : Bool) (n : ℕ) : Machine :=
  .seq (port 27) (walk east n) (shootGeneral east)

theorem found_caches {t : State} (path : Path east T G τ h loc)
    (out : Found east T G τ loc w t)
    (adj : Adjacent (ClippedChain T G) (v.l.eval τ) (v.r.eval τ))
    (lv : loc (v.l.eval τ) = v.l) (rv : loc (v.r.eval τ) = v.r)
    (br : Exact.Bracket τ v (w.eval τ)) :
    bankRegs t (if east then 13 else 12) = .ptr v.l.cache ∧
    bankRegs t (if east then 12 else 13) = .ptr v.r.cache := by
  obtain ⟨l,r,edge,hit,pl,pr⟩ := out
  have left : ((loc l).eval τ).1 ≤ _ := hit.left
  have right : _ < ((loc r).eval τ).1 := hit.right
  rw [path.eval _ edge.1] at left
  rw [path.eval _ edge.2.1] at right
  have eq : ClippedChain T G = upperVertices (discretize T G) := by
    rw [ClippedChain,upperVertices,discretize_exact]
  rw [eq] at adj edge
  obtain ⟨rfl,rfl⟩ := unique_edge adj edge br.left br.right left right
  rw [lv] at pl
  rw [rv] at pr
  exact ⟨pl,pr⟩

/-- The bracket walk and both outward shots share a single heap.
A wing uses n = 20. The walk does not touch either pending descriptor. -/
theorem walkAndShootGeneral_runs (path : Path east T G τ h loc)
    (ready : (Exact.point w).ready h)
    (signs : ∀ z ∈ ClippedChain T G, Exact.XSign true (Exact.point w) τ (loc z))
    (dom : InnerSpan (UpperChain T) (w.eval τ).1) (sub : Seed.Contains h s.heap)
    (atStart : At s w (loc start)) (m : start ∈ ClippedChain T G)
    (lt : Before east start (w.eval τ).1) (bound : Budget east T G start (w.eval τ).1 n)
    (adj : Adjacent (ClippedChain T G) (v.l.eval τ) (v.r.eval τ))
    (lv : loc (v.l.eval τ) = v.l) (rv : loc (v.r.eval τ) = v.r)
    (br : Exact.Bracket τ v (w.eval τ))
    (pair : GeneralPair x sd τ f s.heap c a b v ls rs lo hi)
    (ha : bankRegs s 10 = .ptr a.site.addr) (hb : bankRegs s 11 = .ptr b.site.addr) :
    ∃ t k mid, (walkAndShootGeneral east n).Runs s t k s.size ∧
      Hardware.Audited (walkAndShootGeneral east n) s t k s.size ∧
      Changes (a.cells true) s.heap mid ∧ Changes (b.cells false) mid t.heap ∧
      (∀ i, i ∈ t.heap ↔ i ∈ s.heap) ∧ Seed.Contains f t.heap ∧
      ColumnRay.Done x sd τ c a true t.heap ∧ ColumnRay.Done x sd τ c b false t.heap ∧
      t.heap.lookup a.line.addr = some (lineRow lo) ∧ t.heap.lookup b.line.addr = some (lineRow hi) ∧
      k ≤ rate*n + 199 + C_slice * (ls.length + rs.length + 8) ∧ ls.Disjoint rs := by
  obtain ⟨y,one,keep,hit⟩ := walk_runs path ready signs dom sub atStart m lt bound
  obtain ⟨pl,pr⟩ := found_caches path hit adj lv rv br
  have pair' : GeneralPair x sd τ f y.heap c a b v ls rs lo hi := by rw [keep.1];exact pair
  obtain ⟨t,k,mid,two,_,cl,cr,keys,inc,dl,dr,rl,rr,cost,sep⟩ := shootGeneral_runs pair'
    ((keep.2 _ (by decide) (by decide)).trans ha) ((keep.2 _ (by decide) (by decide)).trans hb) pl pr
  rw [keep.1] at cl keys
  have run := (Routine.seq_runs (port 27) one two).mono le_rfl (max_le le_rfl one.output_size)
  exact ⟨_,_,_,run,Hardware.audited run,cl,cr,keys,inc,dl,dr,rl,rr,by omega,sep⟩


end Wing
end DCH.Unified.Merger.TwoPhaseEngine

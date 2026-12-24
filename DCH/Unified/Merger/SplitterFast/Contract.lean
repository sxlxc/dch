module
public import DCH.Unified.Merger.SplitterFast.Query
public import DCH.Unified.Merger.SplitterFast.Mutate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SplitterFast
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep C_split)
open scoped Classical

/-- Framed physical splitter with one common scale for open mutations, the
logarithmic cut and both protected query modes. All lengths are logical.
The oracle owns its scratch bank, and each released row leaves the owned heap. -/
structure FastSplitterContract where
  C : ℕ
  positive : 0 < C
  scale : ℕ
  scale_pos : 0 < scale
  scale_spec : scale = FingerTree24SplitJoin.C_pot_join
  openPhi : Entries → ℕ → ℕ
  openPhi_spec : openPhi = SplitterFast.openPhi
  openPhi_nil : ∀ p, openPhi [] p = scale*p + 4*K_step
  openPhi_le_linear : ∀ xs p, openPhi xs p ≤ scale*p + C_open*(1+xs.length)
  build_le : C_build ≤ C
  change_le : C_mut+4 ≤ C
  closed : SplitterIO.ClosedRep
  close : Splitter.Code
  join : Splitter.Code
  query : Routine Color.R 10 → Routine Color.R 10
  reclaim : Splitter.Code
  space : ∀ {w xs c p h}, closed w xs c p h → h.keys.card ≤ C * (1 + xs.length)
  sorted : ∀ {w xs c p h}, closed w xs c p h → (xs.map Prod.fst).Pairwise (· < ·)
  closed_empty : ∀ {w c p h}, closed w [] c p h → w = .nil ∧ p = 0 ∧ h = ∅
  close_constant : ∀ {s : Mem} {es p a f},
    Rep (s.reg 0) (s.reg 24) (s.reg 25) es p a → s.heap = a ∪ f → a.Disjoint f →
    ∃ t q h, close.Runs s t 42 (s.size+1) ∧ t.heap = h ∪ f ∧ h.Disjoint f ∧
      closed (t.reg 0) es (SplitterIO.allBoth _) q h ∧ q ≤ openPhi es p ∧
      h.keys.card ≤ a.keys.card+1
  close_runs : ∀ {s : Mem} {es p a f},
    Rep (s.reg 0) (s.reg 24) (s.reg 25) es p a → s.heap = a ∪ f → a.Disjoint f →
    ∃ t q h k, close.Runs s t k (f.keys.card+C*(1+es.length)) ∧
      t.heap = h ∪ f ∧ h.Disjoint f ∧ closed (t.reg 0) es (SplitterIO.allBoth _) q h ∧
      k+q ≤ openPhi es p + C
  join_runs : ∀ (s : Splitter.Mem) (xs ys : Entries) (mid : List Item) (a b g f : Rows) (p q : ℕ),
    Rep (s.reg 0) (s.reg 24) (s.reg 25) xs p a →
    Rep (s.reg 7) (s.reg 8) (s.reg 9) ys q b →
    Splitter.Packet f mid g → s.reg 31 = firstPtr mid →
    s.heap = a ∪ b ∪ g → a.Disjoint b → (a ∪ b).Disjoint g →
    ((xs ++ values mid ++ ys).map Prod.fst).Pairwise (· < ·) →
    ∃ t z h k, join.Runs s t k (f.keys.card + C*(1+xs.length+mid.length+ys.length)) ∧
      t.heap = h ∪ f ∧ h.Disjoint f ∧
      closed (t.reg 0) _ (SplitterIO.joined xs (values mid) ys) z h ∧
      k + z ≤ openPhi xs p + openPhi ys q + C*(1+mid.length)
  query_runs : ∀ (s : Color.State) (xs : Entries) (old c : ProtectedColoring xs.length)
      (p : ℕ) (a f : Rows) (oracle : Routine Color.R 10) (cost : ℕ),
    closed (s.reg (Color.port 0)) xs old p a → s.heap = a ∪ f → a.Disjoint f →
    old.Shrinks c → SplitterIO.Oracle oracle cost f (s.reg (Color.port 4)) (s.reg (Color.port 5)) xs c →
    ∃ t q k, (query oracle).Runs s t k (f.keys.card + C*(1+xs.length)) ∧
      Reply closed xs c t f q ∧ k + (1+cost)*q ≤ (1+cost)*(p+C)
  reclaim_runs : ∀ (s : Splitter.Mem) {xs c p a f}, closed (s.reg 0) xs c p a →
    s.heap = a ∪ f → a.Disjoint f →
    ∃ t, reclaim.Runs s t (C*(1+a.keys.card)) s.size ∧ t.heap = f

  ofList : Splitter.Code
  extendLeft : Splitter.Code
  extendRight : Splitter.Code
  deleteMin : Splitter.Code
  deleteMax : Splitter.Code
  reclaimOpen : Splitter.Code
  ofList_fast_runs : ∀ {s : Mem} {xs : List Item} {f : Rows}
    (_pkt : Packet f xs s.heap) (_cur : s.reg 31 = firstPtr xs)
    (_ord : (xs.map Item.key).Pairwise (· < ·)),
    ∃ t q g w, ofList.Runs s t w (f.keys.card+2*xs.length+1) ∧
      t.heap = g ∪ f ∧ g.Disjoint f ∧ Rep (t.reg 0) (t.reg 24) (t.reg 25) (values xs) q g ∧
      w + openPhi (values xs) q ≤ C_build*(1+xs.length)
  extendLeft_fast_runs : ∀ {s : Mem} {h f : Rows} {p : ℕ} {es : Entries}
    (_b : Rep (s.reg 0) (s.reg 24) (s.reg 25) es p h)
    (_heap : s.heap = h ∪ f) (_d : h.Disjoint f) {k : ℝ} {v : Word}
    (_key : s.reg 2 = .scalar k) (_pay : s.reg 3 = v) (_ord : ∀ x ∈ es, k < x.1),
    let us := (k,v)::es
    ∃ t q g w, extendLeft.Runs s t w (f.keys.card+2*(es.length+1)+1) ∧
      t.heap = g ∪ f ∧ g.Disjoint f ∧ Rep (t.reg 0) (t.reg 24) (t.reg 25) us q g ∧
      w + openPhi us q ≤ openPhi es p + (C_mut+4)
  extendRight_fast_runs : ∀ {s : Mem} {h f : Rows} {p : ℕ} {es : Entries}
    (_b : Rep (s.reg 0) (s.reg 24) (s.reg 25) es p h)
    (_heap : s.heap = h ∪ f) (_d : h.Disjoint f) {k : ℝ} {v : Word}
    (_key : s.reg 2 = .scalar k) (_pay : s.reg 3 = v) (_ord : ∀ x ∈ es, x.1 < k),
    let us := es ++ [(k,v)]
    ∃ t q g w, extendRight.Runs s t w (f.keys.card+2*(es.length+1)+1) ∧
      t.heap = g ∪ f ∧ g.Disjoint f ∧ Rep (t.reg 0) (t.reg 24) (t.reg 25) us q g ∧
      w + openPhi us q ≤ openPhi es p + (C_mut+4)
  deleteMin_fast_runs : ∀ {s : Mem} {h f : Rows} {p : ℕ} {es : Entries}
    (_b : Rep (s.reg 0) (s.reg 24) (s.reg 25) es p h)
    (_heap : s.heap = h ∪ f) (_d : h.Disjoint f),
    let us := es.tail
    let x := es.head?
    ∃ t q g w, deleteMin.Runs s t w s.size ∧ t.heap = g ∪ f ∧ g.Disjoint f ∧
      Rep (t.reg 0) (t.reg 24) (t.reg 25) us q g ∧
      t.reg 29 = (x.map fun e => Word.scalar e.1).getD .nil ∧
      t.reg 30 = (x.map Prod.snd).getD .nil ∧ w + openPhi us q ≤ openPhi es p + (C_mut+4)
  deleteMax_fast_runs : ∀ {s : Mem} {h f : Rows} {p : ℕ} {es : Entries}
    (_b : Rep (s.reg 0) (s.reg 24) (s.reg 25) es p h)
    (_heap : s.heap = h ∪ f) (_d : h.Disjoint f),
    let us := es.dropLast
    let x := es.getLast?
    ∃ t q g w, deleteMax.Runs s t w s.size ∧ t.heap = g ∪ f ∧ g.Disjoint f ∧
      Rep (t.reg 0) (t.reg 24) (t.reg 25) us q g ∧
      t.reg 29 = (x.map fun e => Word.scalar e.1).getD .nil ∧
      t.reg 30 = (x.map Prod.snd).getD .nil ∧ w + openPhi us q ≤ openPhi es p + (C_mut+4)
  reclaimOpen_fast_runs : ∀ {s : Mem} {h f : Rows} {p : ℕ} {es : Entries}
    (_b : Rep (s.reg 0) (s.reg 24) (s.reg 25) es p h)
    (_heap : s.heap = h ∪ f) (_d : h.Disjoint f),
    ∃ t, reclaimOpen.Runs s t (22*h.keys.card+15) s.size ∧ t.heap = f

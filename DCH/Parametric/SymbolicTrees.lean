module

public import DCH.Parametric.SymbolicPages

/-! The finite-support invariant for the addressed B-tree, relocation
events, and cached node extents, through every insertion and split. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.Support
open Perturb Cslib.Algorithms.Lean
open scoped Classical
variable {S : Set Point}

def tree (S : Set Point) : (h : ℕ)→Tree h→Prop
  | 0,t => leaf S t.2
  | h+1,t => page S (tree S h) t.2.dir

def site (S : Set Point) (s : Site) := leaf S s.lo ∧ leaf S s.hi
def event (S : Set Point) (e : Event) := leaf S e.leftHigh ∧ leaf S e.rightLow
def batch (S : Set Point) {h} (b : Batch h) := growth (tree S h) b.result ∧ all (event S) b.events
def logOk (S : Set Point) {h} (z : Log h) := batch S z.batch ∧ all (site S) z.writes

theorem tree_entry {h} {t : Tree h} (ok : tree S h t) : item S (tree S h) (entry h t) := by
  cases h with
  | zero => exact ⟨ok,ok,ok⟩
  | succ h => exact ⟨ok,extremes (P:=tree S h) ok⟩

theorem tree_self {h} {t : Tree h} (ok : tree S h t) : site S (self h t) := (tree_entry ok).2

theorem roots {h} {v : BTree.Growth (Tree h)} (ok : growth (tree S h) v) {xs : List Site} (tail : all (site S) xs) :
    all (site S) (writeRoots h v xs) := by cases v with
  | one a => exact all_cons (tree_self ok) tail
  | two a b => exact all_cons (tree_self ok.1) (all_cons (tree_self ok.2) tail)

theorem attach_ok {h} (old parent : ℕ) (b : Batch h) (es : all (event S) b.events)
    (v : BTree.Growth (Store (Tree h))) (ok : growth (fun w => page S (tree S h) w.dir) v) :
    batch S (attach old parent b v) := by
  cases v with
  | one a => exact ⟨ok,es⟩
  | two a b => exact ⟨ok,all_cons ⟨(extremes ok.1).2,(extremes ok.2).1⟩ es⟩

theorem grow {old new_ : Point→ℕ} (same : ∀ p∈S,old p=new_ p) (g : ℕ) (x : Leaf) (xs : leaf S x)
    (parent fresh h : ℕ) (t : Tree h) (ts : tree S h t) :
    growWrites old g x parent fresh h t=growWrites new_ g x parent fresh h t ∧
      logOk S (growWrites old g x parent fresh h t).ret := by
  induction h generalizing parent fresh with
  | zero =>
    have eq := compare_eq same (a:=.key x.atom) (b:=.key t.2.atom) (leaf_atom xs) (leaf_atom ts)
    refine ⟨by simp only [growWrites,eq],?_⟩
    change logOk S (initial x t fresh (compare old (.key x.atom) (.key t.2.atom)).ret)
    cases (compare old (.key x.atom) (.key t.2.atom)).ret with
    | eq => exact ⟨⟨ts,by intro _ m;contradiction⟩,all_cons (tree_self (h:=0) ts) (by intro _ m;contradiction)⟩
    | lt => exact ⟨⟨⟨xs,ts⟩,by intro _ m;contradiction⟩,all_cons ⟨xs,xs⟩ (all_cons (tree_self (h:=0) ts) (by intro _ m;contradiction))⟩
    | gt => exact ⟨⟨⟨ts,xs⟩,by intro _ m;contradiction⟩,all_cons (tree_self (h:=0) ts) (all_cons ⟨xs,xs⟩ (by intro _ m;contradiction))⟩
  | succ h ih =>
    let p := Page.seek old (.key x.atom) t.2.dir []
    obtain ⟨ps,pok⟩ := seek same (.key x.atom) (leaf_atom xs) t.2.dir ts [] (by intro _ m;contradiction)
    let child := growWrites old g x t.1 fresh h p.ret.1.entry.data
    obtain ⟨cs,cok⟩ := ih t.1 fresh p.ret.1.entry.data pok.1.1
    refine ⟨?_,?_⟩
    · simp only [growWrites,←ps]
      dsimp only [p] at cs
      rw [cs]
    · let moved := child.ret.batch.result.map (entry h)
      have children : growth (item S (tree S h)) moved := by
        have ok : growth (tree S h) child.ret.batch.result := cok.1.1
        cases e : child.ret.batch.result with
        | one a => rw [e] at ok;change growth _ (child.ret.batch.result.map _);rw [e];exact tree_entry ok
        | two a b => rw [e] at ok;change growth _ (child.ret.batch.result.map _) ;rw [e];exact ⟨tree_entry ok.1,tree_entry ok.2⟩
      let update := t.2.repair g p.ret.1 moved
      have formed := attach_ok t.1 parent child.ret.batch cok.1.2 update.ret (repair g t.2 p.ret.1 pok moved children)
      exact ⟨formed,roots formed.1 cok.2⟩

def root (S : Set Point) : Root→Prop | .empty => True | .live h t => tree S h t
def state (S : Set Point) (s : State) := root S s.root ∧ ∀ i,site S (s.extents i)

theorem publish_sites {m : ℕ→Site} (good : ∀ i,site S (m i)) (xs : List Site) (ok : all (site S) xs) :
    ∀ i,site S (publish m xs i) := by
  induction xs with
  | nil => exact good
  | cons e es ih =>
    intro i;by_cases hit : i=e.addr
    · subst i;simpa only [publish,Function.update_self] using ok e List.mem_cons_self
    · simpa only [publish,Function.update_of_ne hit] using ih (fun a ma => ok a (List.mem_cons_of_mem _ ma)) i

theorem put_key {old new_ : Point→ℕ} (same : ∀ p∈S,old p=new_ p) (g : ℕ) (x : Leaf) (key : leaf S x)
    (s : State) (ok : state S s) :
    put old g x s=put new_ g x s ∧ state S (put old g x s).ret.state ∧ all (event S) (put old g x s).ret.events := by
  cases orig : s.root with
  | empty =>
    have valid : tree S 0 (s.fresh,x) := key
    simp only [put,orig];refine ⟨trivial,⟨valid,?_⟩,by intro _ m;contradiction⟩
    intro i;change site S (Function.update s.extents s.fresh (self 0 (s.fresh,x)) i);by_cases eq : i=s.fresh
    · subst i;rw [Function.update_self];exact tree_self valid
    · rw [Function.update_of_ne eq];exact ok.2 i
  | live h t =>
    have was := ok.1;rw [orig] at was
    let z := growWrites old g x s.fresh (s.fresh+1) h t
    have ⟨eq,good⟩ := grow same g x key s.fresh (s.fresh+1) h t was
    refine ⟨by simp only [put,orig,eq],?_⟩
    have terms : growth (tree S h) z.ret.batch.result := good.1.1
    unfold put;rw [orig];dsimp only
    change (state S _ ∧ all (event S) z.ret.batch.events)
    cases br : z.ret.batch.result with
    | one a =>
      rw [br] at terms
      exact ⟨⟨terms,publish_sites ok.2 _ good.2⟩,good.1.2⟩
    | two a b =>
      rw [br] at terms
      have paired : tree S (h+1) (pair s.fresh a b) := link (l:=.tip (entry h a)) (r:=.tip (entry h b)) (tree_entry terms.1) (tree_entry terms.2)
      exact ⟨⟨paired,publish_sites ok.2 _ (all_cons (tree_self paired) good.2)⟩,good.1.2⟩

end DCH.IntervalTree.Sentinels.Symbolic.Support

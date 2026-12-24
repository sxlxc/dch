module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Index.Journal
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Index
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion
open DCH.Unified.JoinDelete Cleanup

open Refine MergerCharges
open FingerTree24Mut (Step)

open SymbolicApply

variable {f g u o base h : Heap} {i a n : ℕ} {r : Row}
    {prev l b : Word} {s t : State}
    {x : Data} {sd : Bool} {T : Finset Point} {H : Finset Shortcut} {τ : Params}
    {w : Loc} {loc : Point → Loc}

structure Track (f base o : Heap) (s : State) (g : Heap) (n : ℕ) : Prop where
  safe : Safe f g
  rows : ∃ u, Split s.heap o u ∧ Log base u (bankRegs s 5) n ∧ CertRefine.Seed.Contains g u

theorem Track.move (tr : Track f base o s g n) (hp : t.heap = s.heap)
    (head : bankRegs t 5 = bankRegs s 5) : Track f base o t g n :=
  ⟨tr.safe,by rw [hp,head];exact tr.rows⟩

theorem Track.inc (tr : Track f base o s g n) : CertRefine.Seed.Contains g s.heap := by
  obtain ⟨_,part,_,inc⟩ := tr.rows
  exact fun _ _ rd => (swapSplit part).read (inc _ _ rd)

theorem Track.own (tr : Track f base o s g n) : CertRefine.Seed.Contains o s.heap := by
  obtain ⟨_,part,_⟩ := tr.rows
  exact fun _ _ rd => part.read rd

theorem Track.extend (tr : Track f base o s g n) (rd : g.lookup i = some r)
    (live : r 6 ≠ .nil) (free : a ∉ s.heap)
    (hp : t.heap = install s.heap i a r l b (bankRegs s 5))
    (hd : bankRegs t 5 = .ptr a) : Track f base o t (g.insert i (mark r l b)) (n+1) := by
  obtain ⟨u,part,log,inc⟩ := tr.rows
  have read := inc _ _ rd
  have m := Finmap.mem_of_lookup_eq_some read
  obtain ⟨uo,ug⟩ := part.fresh free
  have ne : a ≠ i := by rintro rfl;exact ug m
  have off : i ∉ o := (swapSplit part).sep _ m
  refine ⟨tr.safe.trans (mark_safe rd live _ _),?_⟩
  rw [hp,hd]
  refine ⟨install u i a r l b (bankRegs s 5),
    swapSplit ((((swapSplit part).insert off _).insert uo _)),log.push read ug,?_⟩
  intro j row lk
  unfold install
  by_cases eq : j = i
  · subst j
    rw [Finmap.lookup_insert_of_ne _ ne.symm,Finmap.lookup_insert]
    rwa [Finmap.lookup_insert] at lk
  rw [Finmap.lookup_insert_of_ne _ eq] at lk
  have ja : j ≠ a := by rintro rfl;exact ug (Finmap.mem_of_lookup_eq_some (inc _ _ lk))
  rw [Finmap.lookup_insert_of_ne _ ja,Finmap.lookup_insert_of_ne _ eq]
  exact inc _ _ lk

def push : Step R_tp 10 := .seqList [
  .read (high 6) 4 (port 1), .read (high 6) 5 (port 2),
  .write (high 6) 4 (high 13), .write (high 6) 5 (high 12),
  .alloc (port 3), .write (port 3) 0 (high 6),
  .write (port 3) 1 (port 1), .write (port 3) 2 (port 2),
  .write (port 3) 3 (high 5), .copy (port 3) (high 5), .copy (high 13) (high 12)]

def Continues (s t : State) := bankRegs t 0 = bankRegs s 0 ∧
  bankRegs t 1 = bankRegs s 1 ∧ bankRegs t 2 = bankRegs s 2 ∧
  bankRegs t 15 = bankRegs s 15 ∧ bankRegs t 12 = bankRegs s 13

theorem push_runs (tr : Track f base o s g n) (rd : g.lookup i = some r)
    (live : r 6 ≠ .nil) (pivot : bankRegs s 6 = .ptr i) :
    ∃ t, (push.toRoutine (port 27)).Runs s t 21 (s.size+1) ∧ Continues s t ∧
      Track f base o t (g.insert i (mark r (bankRegs s 13) (bankRegs s 12))) (n+1) := by
  let a := s.heap.keys.sup Nat.succ
  let reg := (((((s.put (port 1) (r 4)).put (port 2) (r 5)).put (port 3) (.ptr a)).put
    (high 5) (.ptr a)).put (high 12) (bankRegs s 13)).reg
  let t : State := ⟨reg,install s.heap i a r (bankRegs s 13) (bankRegs s 12) (bankRegs s 5)⟩
  have read := tr.inc _ _ rd
  have ms := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some read)
  have ev : push.exec s = some t := by
    have p : s.reg (high 6) = .ptr i := pivot
    have key (r : Row) : (s.heap.insert i r).keys = s.heap.keys := by
      rw [keys_insert_eq,Finset.insert_eq_of_mem ms]
    have eq (q : Fin 32) : bankRegs s q = s.reg (high q) := rfl
    simp (disch := first | exact apart _ _ | exact (apart _ _).symm | apply Exact.high_ne; decide | apply Fusion.ports; decide | decide) [push,Step.exec,Step.seqList,Store.put,t,reg,a,install,p,read,key,eq,mark]
    congr 1
    funext k
    fin_cases k <;> rfl
  refine ⟨t,(Step.sound _ _ ev).1,?_,tr.extend rd live (fresh_notMem_heap _) rfl ?_⟩
  · change t.reg (high 0) = s.reg (high 0) ∧ t.reg (high 1) = s.reg (high 1) ∧
      t.reg (high 2) = s.reg (high 2) ∧ t.reg (high 15) = s.reg (high 15) ∧
      t.reg (high 12) = bankRegs s 13
    simp (disch := first | exact apart _ _ | exact (apart _ _).symm | apply Exact.high_ne; decide | apply Fusion.ports; decide | decide) [t,reg,Store.put]
  change t.reg (high 5) = _
  simp (disch := first | exact apart _ _ | exact (apart _ _).symm | apply Exact.high_ne; decide | apply Fusion.ports; decide | decide) [t,reg,Store.put,a]

def Retains (x : Data) (sd : Bool) (τ : Params) (T : Finset Point) (H : Finset Shortcut)
    (f g h : Heap) :=
  ∀ v, Access.Cache f v → AtVertex x sd τ T H g v → AtVertex x sd τ T H h v

theorem Retains.trans {k : Heap} (p : Retains x sd τ T H f g h) (q : Retains x sd τ T H f h k) :
    Retains x sd τ T H f g k := fun v c hit => q v c (p v c hit)

theorem record (path : Wing.Path true T H τ g loc)
    (inv : ∀ v ∈ x.lane sd, loc (v.eval τ) = v)
    (found : Wing.Found true T H τ loc w s) (tr : Track f base o s g n)
    (cache : Access.Cache f w) (pivot : bankRegs s 6 = .ptr w.cache) :
    ∃ t h, (push.toRoutine (port 27)).Runs s t 21 (s.size+1) ∧ Continues s t ∧
      Track f base o t h (n+1) ∧ Retains x sd τ T H f g h ∧ AtVertex x sd τ T H h w := by
  obtain ⟨r,rd,_,_,_,back⟩ := tr.safe.cache cache
  obtain ⟨t,go,cont,track⟩ := push_runs tr rd (by rw [back];simp) pivot
  let h := g.insert w.cache (mark r (bankRegs s 13) (bankRegs s 12))
  have cur : AtVertex x sd τ T H h w := by
    intro win ml mr edge br
    obtain ⟨left,right⟩ := Wing.found_caches path found edge (inv _ ml) (inv _ mr) br
    refine ⟨_,Finmap.lookup_insert _,?_,?_⟩
    · simp (disch := first | exact apart _ _ | exact (apart _ _).symm | apply Exact.high_ne; decide | apply Fusion.ports; decide | decide) [mark];exact left
    simp [mark];exact right
  refine ⟨t,h,go,cont,track,?_,cur⟩
  intro v cv prior win ml mr edge br
  by_cases e : v.cache = w.cache
  · have same := Scan.cache_eq (cache_tag cache) (v:=v.point) (by rw [←e];exact cache_tag cv)
    rw [e]
    exact cur win ml mr edge (by simpa only [Loc.eval,same] using br)
  obtain ⟨_,lk,rest⟩ := prior win ml mr edge br
  exact ⟨_,(Finmap.lookup_insert_of_ne _ e).trans lk,rest⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Index

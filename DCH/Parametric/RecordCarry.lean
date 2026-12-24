module

public import DCH.Parametric.RowMemory
public import DCH.Parametric.LiftFrame
public import DCH.Parametric.SymbolicEmit
import Mathlib.Tactic

/-! All chunk accesses in an insertion, including short-lived
intermediate blocks, go through the current immutable named row cells.
The next table is supported exactly on the post-insertion block slots. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.RecordCatalog
open Kinetic ChainTree IntervalTree Sentinels.Symbolic.RecordKeys Cslib.Algorithms.Lean
open scoped Classical
abbrev RCall := Sentinels.Symbolic.RecordKeys.Call

structure HeapRows (tag : Point→ℕ) (t : Table) (cs : List Piece) (cap : ℕ) : Prop extends Memory tag t cs where
  small : ∀ i∈ids cs,i<cap

theorem HeapRows.perm {tag t a b n} (s : HeapRows tag t a n) (p : a.Perm b) : HeapRows tag t b n :=
  ⟨s.toMemory.perm p,fun i m => s.small i ((p.map Piece.name).mem_iff.mpr m)⟩

theorem HeapRows.extend {tag t old stay base} (s : HeapRows tag t (old++stay) base)
    (new_ : List Piece) {k} (issued : ids new_=List.range' base k) :
    HeapRows tag (install (clear t old) (images tag new_)) (new_++stay) (base+k) := by
  have stayBound (i) (m : i∈ids stay) : i<base := s.small i (by simpa only [ids,List.map_append] using List.mem_append_right (ids old) m)
  have unique : (ids stay).Nodup := (List.nodup_append.mp (show (ids old++ids stay).Nodup from by simpa only [ids,List.map_append] using s.unique)).2.1
  have ready : (ids stay++ids new_).Nodup := by
    rw [issued];exact List.nodup_append.mpr ⟨unique,List.nodup_range',fun a ha b hb eq => (stayBound a ha).not_ge (eq ▸ (List.mem_range'_1.mp hb).1)⟩
  refine ⟨s.toMemory.patch _ ready,?_⟩
  intro i m;change i∈(new_++stay).map Piece.name at m
  rw [List.map_append] at m
  rcases List.mem_append.mp m with fresh|old
  · exact (List.mem_range'_1.mp (issued ▸ fresh)).2
  · exact (stayBound i old).trans_le (Nat.le_add_right ..)

theorem split_range {a b : List ℕ} {base n} (same : a++b=List.range' base n) :
    a=List.range' base a.length ∧ b=List.range' (base+a.length) b.length ∧ n=a.length+b.length := by
  have len : n=a.length+b.length := by simpa using (congrArg List.length same).symm
  have le : a.length≤n := by omega
  have left := congrArg (List.take a.length) same
  have right := congrArg (List.drop a.length) same
  rw [List.take_left,List.take_range'_of_length_ge le] at left
  rw [List.drop_left,List.drop_range',Nat.mul_one,show n-a.length=b.length by omega] at right
  exact ⟨left,right,len⟩

def gather {σ rep} (t : Table) : List (Birth (σ:=σ) rep)→List Promotion→TimeM ℕ (Table×List RCall)
  | b::bs,z::zs =>
    let written := publishRows t z b.chain
    let after := install (clear t z.old.flatten) written.ret.1
    let next := gather after bs zs
    ⟨(next.ret.1,written.ret.2::next.ret.2),written.time+next.time+3*(z.old.flatten.length+written.ret.1.length)+2⟩
  | _,_ => ⟨(t,[]),1⟩

def fee (z : Promotion) := 100*(Nat.clog 2 z.old.length+1)*
  ((z.old.map lineCount).sum+lineCount z.issued.born+z.old.length+1)

theorem promote_work {σ ops rep φ C h} {hs : Merger.Spec (σ:=σ) ops rep φ C} {b : Birth rep} {z : Promotion}
    (proper : b.Valid hs) (mat : Matched h z b) (tag : Point→ℕ) (t : Table)
    (ok : ∀ cs∈z.old,Valid tag t cs) :
    let a := publishRows t z b.chain
    a.time+3*(z.old.flatten.length+a.ret.1.length)+2≤fee z := by
  obtain ⟨stored,_,price⟩ := promote proper mat tag t ok
  have gone : b.retired.flatten.length=(z.old.map lineCount).sum := by
    rw [←mat.2.1,List.length_flatten,List.map_map];rfl
  have issued : b.chain.length=lineCount z.issued.born := by
    unfold lineCount;rw [mat.2.2.2.1,show (sequence z.issued.tree).flatMap Piece.points=UpperChain b.output.lines from mat.2.2.1.1,proper.2.2.2.1]
  have oldSz : z.old.flatten.length≤(z.old.map lineCount).sum := by
    rw [List.length_flatten];exact List.sum_le_sum (fun a _ => pieces_le_lines a)
  have newSz := pieces_le_lines z.issued.born
  have more := symbolic_describe_time none none z.issued.born
  rw [gone,issued] at price
  dsimp only;rw [stored,List.length_map];unfold fee
  let k := Nat.clog 2 z.old.length
  let m := (z.old.map lineCount).sum
  let n := lineCount z.issued.born
  let g := z.old.length
  change (publishRows t z b.chain).time+3*(z.old.flatten.length+z.issued.born.length)+2≤100*(k+1)*(m+n+g+1)
  change (publishRows t z b.chain).time≤(k+1)*(4*m+g+3)+_+9*(m+n+z.issued.born.length+g)+5 at price
  change z.old.flatten.length≤m at oldSz
  change z.issued.born.length≤n at newSz
  change _≤26*n+1 at more
  nlinarith only [price,more,oldSz,newSz,Nat.zero_le (k*m),Nat.zero_le (k*n),Nat.zero_le (k*g),Nat.zero_le k,
    Nat.zero_le m,Nat.zero_le n,Nat.zero_le g]

theorem gather_ok {σ ops rep φ C h} {hs : Merger.Spec (σ:=σ) ops rep φ C} {before bs zs after}
    (st : CarryStages (h:=h) before bs zs after) (proper : ∀ b∈bs,b.Valid hs) (matched : zs.Forall₂ (Matched h) bs)
    (tag : Point→ℕ) (t : Table) (n k : ℕ) (s : HeapRows tag t (allPieces before) n)
    (range : zs.flatMap Promotion.names=List.range' n k) :
    let got := gather t bs zs
    HeapRows tag got.ret.1 (allPieces after) (n+k) ∧ got.ret.2=(zs.map (Promotion.symbolic tag)).map (Sentinels.Symbolic.RecordKeys.Call.named tag) ∧
      got.time≤(zs.map fee).sum+1 := by
  induction st generalizing t n k with
  | stop vs =>
    have zero : k=0 := by simpa using (congrArg List.length range).symm
    subst k;exact ⟨s,rfl,le_rfl⟩
  | @join birth z bs zs after old rest f _ _ _ _ _ retired created tail ih =>
    obtain ⟨head,matchTail⟩ := List.forall₂_cons.mp matched
    let gone := z.old.flatten
    let stay := allPieces rest
    have beforeEq : allPieces (old++rest)=gone++stay := by simp [gone,stay,allPieces,retired,List.flatMap_def]
    have si : HeapRows tag t (gone++stay) n := beforeEq ▸ s
    have good (cs) (m : cs∈z.old) : Valid tag t cs := fun c mc => si.current _ (List.mem_append_left _ (List.mem_flatten.mpr ⟨cs,m,mc⟩))
    obtain ⟨mem,call,_⟩ := promote (proper _ List.mem_cons_self) head tag t good
    obtain ⟨labels,remaining,len⟩ := split_range range
    change ids z.issued.born=List.range' n _ at labels
    have bnd := si.extend _ labels
    let stored := (publishRows t z birth.chain).ret
    let next := install (clear t gone) stored.1
    have frameEq : allPieces (f::rest)=z.issued.born++stay := by rw [created];rfl
    have ni : HeapRows tag next (allPieces (f::rest)) (n+(ids z.issued.born).length) := by
      rw [frameEq];change HeapRows tag (install (clear t gone) (publishRows t z birth.chain).ret.1) _ _
      rw [mem];exact bnd
    obtain ⟨a,b,work⟩ := ih (fun b m => proper _ (List.mem_cons_of_mem _ m)) matchTail next _ _ ni remaining
    have paid : n+k=n+(ids z.issued.born).length+(zs.flatMap Promotion.names).length := by
      change k=(ids z.issued.born).length+(zs.flatMap Promotion.names).length at len;omega
    refine ⟨paid ▸ a,?_,?_⟩
    · change stored.2::(gather next bs zs).ret.2=_
      rw [show stored.2=_ from call,b];rfl
    · have charge := promote_work (proper birth List.mem_cons_self) head tag t good
      change (publishRows t z birth.chain).time+(gather next bs zs).time+3*(gone.length+stored.1.length)+2≤fee z+(zs.map fee).sum+1
      change (publishRows t z birth.chain).time+3*(gone.length+stored.1.length)+2≤fee z at charge
      omega

def addRows {σ rep dep} (t : Table) (a : Added (σ:=σ) rep dep) (p : Row) : TimeM ℕ (Table×List RCall) :=
  let created := partition a.singleton.born [p]
  let first := Sentinels.Symbolic.RecordKeys.describe none none (created.map (fun x => x.2.rows))
  let next := gather (install t created) a.primary.births a.joins
  ⟨(next.ret.1,.publish [] first.ret::next.ret.2),next.time+first.time+8⟩

theorem addRows_ok {σ ops rep φ C H D j} {hs : Merger.Spec (σ:=σ) ops rep φ C} {A : Instance H D}
    (f : Frame hs A j) (p : Point) (large : 256≤j) (room : f.epoch.count+1≤2^(j+1)) (fresh : p∉f.epoch.lines)
    (tag : Point→ℕ) (t : Table) (s : HeapRows tag t (allPieces (f.store.views f.valid)) f.fresh) :
    let z := f.add p large room fresh
    let got := addRows t z.data (Row.ofPoint tag p)
    HeapRows tag got.ret.1 (allPieces (z.after.store.views z.after.valid)) z.after.fresh ∧
      got.ret.2=(z.data.symbolic tag).map (Sentinels.Symbolic.RecordKeys.Call.named tag) ∧
      got.time≤(z.data.joins.map fee).sum+40 := by
  let z := f.add p large room fresh
  let a := z.data
  let P := BlockState.primary hs
  have pos : 0<rankBudget j := Nat.add_pos_left (by decide) _
  obtain ⟨seed,line,one,st⟩ := add_stages f p large room fresh
  have named := added_names hs f.store (degree j) (rankBudget j) pos p z.data z.returned
  have bound : z.after.fresh=f.fresh+z.data.issues := by
    change z.after.store.fresh=_;rw [←z.updated];exact named.2
  obtain ⟨first,rest,len⟩ := split_range named.1
  change ids a.singleton.born=List.range' f.fresh _ at first
  have si : HeapRows tag t ([]++allPieces (f.store.views f.valid)) f.fresh := s
  have pi := si.extend _ first
  let start := install t (images tag a.singleton.born)
  have init : HeapRows tag start (allPieces (seed::f.store.views f.valid)) (f.fresh+(ids a.singleton.born).length) := by
    change HeapRows tag start (sequence seed.tree++_) _
    rw [←one];exact pi
  have src := (add_origin hs f.store (degree j) (rankBudget j) p a z.returned).1
  have events := birth_origin hs f.epoch.head (degree j) p a.primary src
  have apart := Lifted.add_apart f p fresh
  have all_ := (journal_ok hs (degree j) 0 (P.singleton p).ret _ apart (le_of_eq (P.leaf_weight p).symm) f.epoch.valid.1.positive).2.1
  have proper : ∀ b∈a.primary.births,b.Valid hs := events ▸ all_
  obtain ⟨next,cs,wk⟩ := gather_ok st proper z.reports tag start _ _ init rest
  have chain : a.singleton.born.flatMap Piece.points=[p] := by
    rw [show a.singleton.born=sequence seed.tree from one]
    exact seed.valid.1.trans (line ▸ single_chain p)
  have installed : partition a.singleton.born [Row.ofPoint tag p]=images tag a.singleton.born := by
    have same := partition_of tag a.singleton.born [];rw [chain] at same;exact same
  have reports := describe_named tag none none (a.singleton.born.map Piece.points)
  change Sentinels.Symbolic.RecordKeys.describe none none _=_ at reports
  have size : z.after.fresh=f.fresh+(ids a.singleton.born).length+(a.joins.flatMap Promotion.names).length := by
    rw [bound];change z.data.issues=(ids a.singleton.born).length+(a.joins.flatMap Promotion.names).length at len;omega
  change HeapRows tag (gather (install t (partition a.singleton.born [Row.ofPoint tag p])) a.primary.births a.joins).ret.1 _ _ ∧ _
  rw [installed,size]
  refine ⟨next,?_,?_⟩
  · change (addRows t a (Row.ofPoint tag p)).ret.2=(a.symbolic tag).map (Sentinels.Symbolic.RecordKeys.Call.named tag)
    simp only [addRows,installed,images,report_pts,reports,Added.symbolic,List.map_cons]
    exact congrArg (List.cons (.publish [] ((symbolicReports none none a.singleton.born).map (Report.named tag)))) cs
  · have oneCost := symbolic_describe_time none none a.singleton.born
    have oneLen : lineCount a.singleton.born=1 := congrArg List.length chain
    rw [oneLen] at oneCost
    change (addRows t a (Row.ofPoint tag p)).time≤(a.joins.map fee).sum+40
    simp only [addRows,installed,images,report_pts,reports]
    change (gather start a.primary.births a.joins).time+_+8≤_
    change (gather start a.primary.births a.joins).time≤(a.joins.map fee).sum+1 at wk
    omega

end DCH.Parametric.Outer.Catalog.RecordCatalog

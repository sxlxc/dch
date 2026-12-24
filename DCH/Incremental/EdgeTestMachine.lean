module

public import DCH.Incremental.NeighborPayload
import Mathlib.Tactic

/-! Native edge tests for the two endpoint searches and contact.
All comparisons use products of coordinate differences with positive
horizontal spans, including collinear triples with a strict decision. -/
@[expose] public section
noncomputable section
namespace DCH.Incremental.NeighborPayload
open PointerMachine Merger Merger.Physical.BridgeCode RBTree RBNode Columns.TreeMachine BoundaryMachine
open FingerTree.ReadCode.Block (Heap)
open IntervalTree.BTree.Addressed.DirectoryMachine (row)
open scoped Classical

def situated (h : Heap 4) (read : Word → Neighbors) (w : Word) :=
  Resident h w (read w) ∧ ∃ S, (read w).Valid S

def adjacentHandle (left : Bool) := if left then (2 : Fin 4) else 3
def fetch (left : Bool) : Code := ops [.read 1 0 4,.read 1 1 5,.read 1 (adjacentHandle left) 6]
def fetched (s : Mem) (p : Point) (link : Word) := ((s.put 4 (.scalar p.1)).put 5 (.scalar p.2)).put 6 link

theorem fetch_exec (s : Mem) {p : Point} {a l r} (base : s.reg 1=.ptr a)
    (rd : s.heap.lookup a=some (row (.scalar p.1) (.scalar p.2) l r)) (left : Bool) :
    (fetch left).exec s=some (fetched s p (if left then l else r)) := by
  cases left <;> simp [fetch,adjacentHandle,ops,Script.exec,Atom.exec,fetched,Store.put,base,rd,row]

def fetchAdjacent : Code := ops [.read 6 1 7,.read 6 0 6]
def adjacent (s : Mem) (q : Point) := (s.put 7 (.scalar q.2)).put 6 (.scalar q.1)

theorem fetchAdjacent_exec (s : Mem) {w q} (ptr : s.reg 6=w) (at_ : AtPoint s.heap w q) :
    fetchAdjacent.exec s=some (adjacent s q) := by
  obtain ⟨a,xs,addr,rd,x,y⟩ := at_
  simp [fetchAdjacent,ops,Script.exec,Atom.exec,ptr,addr,rd,x,y,adjacent,Store.put]

def slopeProducts (ax ay cx cy : Fin 16) : Code := ops [
  .assignment (.arithmetic .sub cy 5 8), .assignment (.arithmetic .sub 4 ax 9),
  .assignment (.arithmetic .mul 8 9 10), .assignment (.arithmetic .sub 5 ay 8),
  .assignment (.arithmetic .sub cx 4 9), .assignment (.arithmetic .mul 8 9 11)]

def edgeCompare (left : Bool) : Code := .seq (if left then slopeProducts 6 7 12 13 else slopeProducts 12 13 6 7)
  (decideLess 10 11 true)

theorem edgeCompare_exec (s : Mem) (left : Bool) (n q p : Point)
    (x : s.reg 4=.scalar n.1) (y : s.reg 5=.scalar n.2) (a : s.reg 6=.scalar q.1) (b : s.reg 7=.scalar q.2)
    (c : s.reg 12=.scalar p.1) (d : s.reg 13=.scalar p.2)
    (sorted : if left then q.1<n.1 ∧ n.1<p.1 else p.1<n.1 ∧ n.1<q.1) :
    ∃ u,(edgeCompare left).exec s=some u ∧ u.reg 2=flag (if left then decide (edgeSlope n p<edgeSlope q n)
      else decide (edgeSlope n q<edgeSlope p n)) := by
  cases left <;> simp only [Bool.false_eq_true,reduceIte] at sorted ⊢
  all_goals
    simp only [edgeSlope,div_lt_div_iff₀ (sub_pos.mpr sorted.2) (sub_pos.mpr sorted.1)]
    simp [edgeCompare,slopeProducts,ops,decideLess,result,flag,Merger.Physical.BridgeCode.set,assign,
      Script.exec,Atom.exec,Arithmetic.eval,Assignment.eval,Comparison.target,x,y,a,b,c,d,Store.put]
    split <;> simp_all

def endpointTest (left : Bool) : Code := .seq (fetch left)
  (.branch (if left then .less 4 12 else .less 12 4)
    (.branch (.equal 6 15) (result true) (.seq fetchAdjacent (edgeCompare left))) (result false))

private theorem endpoint_safe (side : Bool) : ReadTest (endpointTest side) := by
  cases side <;> simp [endpointTest,fetch,fetchAdjacent,edgeCompare,slopeProducts,ops,decideLess,result,
    ReadTest,ReadAtom,Merger.Physical.BridgeCode.set,assign,Scratch]

private theorem survivor (side : Bool) (p : Point) (N : Neighbors)
    (yes : if side then N.point.1<p.1 else p.1<N.point.1) :
    keep side p N=(if side then N.prev else N.next).all (fun q =>
      if side then decide (edgeSlope N.point p<edgeSlope q N.point) else decide (edgeSlope N.point q<edgeSlope p N.point)) := by
  cases side <;> simp_all [keep,key,Neighbors.withSingleton,lt_asymm]

private theorem neighbor_order {N : Neighbors} {S : Finset Point} (ok : N.Valid S) (side : Bool) {q : Point}
    (at_ : (if side then N.prev else N.next)=some q) : if side then q.1<N.point.1 else N.point.1<q.1 := by
  cases side
  · have h := ok.next_ok
    change N.next=some q at at_
    rw [at_] at h;exact h.2.2.1
  · have h := ok.prev_ok
    change N.prev=some q at at_
    rw [at_] at h;exact h.2.2.1

theorem endpoint_test (h : Heap 4) (env : Fin 16 → Word) (p : Point) (side : Bool) (read : Word → Neighbors)
    (nil_ : env 15=.nil) (ex : env 12=.scalar p.1) (ey : env 13=.scalar p.2) :
    Test (endpointTest side) h env (situated h read) (fun w => keep side p (read w)) := by
  apply makeTest (endpoint_safe side)
  intro s w heap args word rep
  obtain ⟨⟨a,l,r,ptr,rd,lp,rp⟩,S,valid⟩ := rep
  let N := read w
  let hlink := if side then l else r
  let neighbor := if side then N.prev else N.next
  let z := fetched s N.point hlink
  have link : AtOption h hlink neighbor := by cases side <;> assumption
  have init := fetch_exec s (word.trans ptr) (heap ▸ rd) side
  have x : z.reg 4=.scalar N.point.1 := rfl
  have y : z.reg 5=.scalar N.point.2 := rfl
  have lnk : z.reg 6=hlink := rfl
  have qx : z.reg 12=.scalar p.1 := (args 12 (by decide)).trans ex
  have qy : z.reg 13=.scalar p.2 := (args 13 (by decide)).trans ey
  have zero : z.reg 15=.nil := (args 15 (by decide)).trans nil_
  let hit := if side then N.point.1<p.1 else p.1<N.point.1
  have test : ((if side then Comparison.less 4 12 else .less 12 4) : Comparison 16).target z=some (decide hit) := by
    cases side <;> simp [hit,Comparison.target,x,qx]
  rw [endpointTest,Script.exec,init,Option.bind_some]
  change ∃ u,(Script.branch _ _ _ : Code).exec z=some u ∧ u.reg 2=flag (keep side p N)
  by_cases yes : hit
  · rw [survivor side p N yes]
    change ∃ u : Mem,_ ∧ u.reg 2=flag (neighbor.all _)
    simp only [Script.exec,test,yes,decide_true,Option.bind_some,reduceIte]
    cases pick : neighbor with
    | none =>
      rw [pick] at link
      have missing : z.reg 6=.nil := lnk.trans link
      exact ⟨z.put 2 (flag true),by simp [Comparison.target,missing,zero,result_exec],rfl⟩
    | some q =>
      rw [pick] at link
      have live : z.reg 6≠.nil := by obtain ⟨i,_,e,_,_,_⟩ := link;rw [lnk,e];simp
      let m := adjacent z q
      have load_ : fetchAdjacent.exec z=some m := fetchAdjacent_exec z lnk (heap ▸ link)
      have ord := neighbor_order valid side pick
      obtain ⟨u,ev,bit⟩ := edgeCompare_exec m side N.point q p x y rfl rfl qx qy
        (by cases side <;> exact ⟨by first | exact yes | exact ord,by first | exact yes | exact ord⟩)
      exact ⟨u,by simp [Comparison.target,live,zero,load_,ev],bit⟩
  · have off : keep side p N=false := by cases side <;> simp [hit] at yes <;> simp [keep,key,yes.not_gt]
    exact ⟨z.put 2 (flag false),by simp [Script.exec,test,yes,result_exec],by rw [off];rfl⟩

end DCH.Incremental.NeighborPayload

module

public import DCH.IntervalTree.PhysicalPlacement
import Mathlib.Tactic

/-! Sum the actual secondary operations of an epoch. The set of nodes
used to telescope heap credit is collected from the finite execution,
including every intermediate endpoint split and external deletion. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Maintenance
open Parametric Kinetic BTree Cslib.Algorithms.Lean BucketMemory Set
open scoped Classical
variable {H : Type} {D : ℕ→ℕ}

inductive SecondaryCall where
  | publish (retired : List ℕ) (born : List Payload)
  | erase (ticket : ℕ)

namespace SecondaryCall

def exec (hp : VerticalHeap H D) (point : ℕ→Point) (tag : Point→ℕ) (j : ℕ) (s : Mutable H) :
    SecondaryCall → TimeM ℕ (Mutable H)
  | .publish ids born => transact hp point tag (degree j) s ids born
  | .erase i => discard hp point s i

def chunks : SecondaryCall → ℕ
  | .publish _ born => born.length
  | .erase _ => 0

def volume (tag : Point→ℕ) : SecondaryCall → ℕ
  | .publish ids born => ids.length + (reportHandles tag born).length
  | .erase _ => 0

def erased : SecondaryCall → ℕ
  | .publish .. => 0
  | .erase _ => 1

def fails (hp : VerticalHeap H D) (point : ℕ→Point) (tag : Point→ℕ) (j : ℕ) (s : Mutable H) : SecondaryCall → ℕ
  | .publish ids born => (tested hp point tag (degree j) s ids born).length
  | .erase _ => 0

def endpoints : SecondaryCall → List ℝ
  | .publish _ born => endpointStream born
  | .erase _ => []

theorem endpoints_length (a : SecondaryCall) : a.endpoints.length = 2*a.chunks := by
  cases a with
  | erase => rfl
  | publish ids born =>
    change (endpointStream born).length=2*born.length
    induction born with
    | nil => rfl
    | cons r rs ih =>
      change (endpointStream rs).length+1+1=2*(rs.length+1)
      omega

def support (j : ℕ) (s : Mutable H) (past : List ℝ) : SecondaryCall → Finset ℕ
  | .publish _ born =>
    let xs := endpointStream born
    touchedNodes (degree j) past xs ∪ (Addressed.run (degree j) (xs.reverse++past)).ret.root.labels.toFinset
  | .erase i => (s.db.links.actual.owner i).toList.toFinset

/-- The domain obligations for cost are geometric representation,
occupancy and ticket consistency, all at the actual input state. -/
inductive Legal (hp : VerticalHeap H D) (point : ℕ→Point) (tag : Point→ℕ) (j : ℕ) (s : Mutable H) :
    SecondaryCall → Prop where
  | publish {A pool} (bs cs : Finset (Finset Point))
      (part nextPart : ∀ B, Maintained.Partition B (chunkSize j))
      (few : bs.card≤blockCap j ∧ cs.card≤blockCap j)
      (sound : Sound hp point (degree j) A s) (repr : Rep j hp point bs A s.toState)
      (apart : (↑bs : Set (Finset Point)).Pairwise Disjoint) (sep : PairSeparated (↑(bs.biUnion id) : Set Point))
      (ticket : ∀ p ∈ bs.biUnion id,point (tag p)=p) (ticket' : ∀ p ∈ cs.biUnion id,point (tag p)=p)
      (scope : s.Within pool) (inj : Set.InjOn point pool) (frame old born : List Payload)
      (pub : Published s A tag (frame++old)) (prior : ∀ r ∈ frame++old,r ∈ catalogs (catalogsOf bs part))
      (now : ∀ r ∈ frame++born,r ∈ catalogs (catalogsOf cs nextPart))
      (off : ∀ i ∈ reportHandles tag frame,i ∉ reportHandles tag old) (gone : ∀ i ∈ reportHandles tag old,i ∈ pool)
      (allow : ∀ r ∈ born,∀ a ∈ r.arcs,tag a.point ∈ pool) : Legal hp point tag j s (.publish (reportHandles tag old) born)
  | erase {A} (i : ℕ) (bs : Finset (Finset Point)) (part : ∀ B,Maintained.Partition B (chunkSize j))
      (sound : Sound hp point (degree j) A s) (few : bs.card≤blockCap j)
      (ticket : ∀ p ∈ bs.biUnion id,point (tag p)=p)
      (pub : SubPublished s A tag (catalogs (catalogsOf bs part)))
      (bounded : ∀ x ∈ s.endpoints.root.forget.keys,x ∈ Icc (-1) 1) : Legal hp point tag j s (.erase i)

def fee (hp : VerticalHeap H D) (tag : Point→ℕ) (j : ℕ) (a : SecondaryCall) (nfail : ℕ) :=
  a.chunks*(20*j+9)+a.volume tag*(6*rate hp (2*j^4)+60)+6+
  a.erased*(48+(6*hp.factor+32)*logBudget (j^4))+
  (a.erased+nfail)*(hp.factor*(D (j^4)+1))

theorem Legal.price {j hp point tag s a} (hj : 256≤j) (mon : Monotone D)
    (valid : Legal (H:=H) (D:=D) hp point tag j s a) (past : List ℝ) (U : Finset ℕ)
    (track : s.endpoints = (Addressed.run (degree j) past).ret)
    (room : past.length+a.endpoints.length ≤ 2^(j+6)) (inside : a.support j s past ⊆ U) :
    let next := a.endpoints.reverse++past
    let out := a.exec hp point tag j s
    out.ret.endpoints=(Addressed.run (degree j) next).ret ∧
      out.time+bank hp (2*j^4) U out.ret.db+clock hp j past ≤
        bank hp (2*j^4) U s.db+clock hp j next+a.fee hp tag j (a.fails hp point tag j s) := by
  cases valid with
  | publish bs cs part nextPart few sound repr apart sep tk tk' scope inj frame old born pub prior now off gone allow =>
    have cost := transaction_budget hj mon hp point tag s sound bs cs part nextPart few repr apart sep tk tk' _ scope inj frame old born pub prior now off gone allow U past track room
      (fun _ hit => inside (Finset.mem_union_left _ hit)) (fun _ hit => inside (Finset.mem_union_right _ (List.mem_toFinset.mpr hit)))
    exact ⟨cost.1,by simpa only [exec,endpoints,fee,chunks,volume,erased,fails,Nat.zero_mul,Nat.add_zero,Nat.zero_add,Nat.add_assoc] using cost.2⟩
  | erase i bs part sound few tk pub bounded =>
    have cost := discard_work hj mon hp point tag s sound bs part few tk pub bounded i U (fun u atU => inside (by simp [support,atU]))
    refine ⟨track,?_⟩
    simp only [endpoints,List.reverse_nil,List.nil_append,exec,fee,chunks,volume,erased,fails,Nat.zero_mul,Nat.zero_add,Nat.add_zero,Nat.one_mul]
    omega

end SecondaryCall
end DCH.IntervalTree.Maintenance

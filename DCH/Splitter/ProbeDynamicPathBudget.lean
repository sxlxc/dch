module

public import DCH.Splitter.ProbeDynamicPath
import Mathlib.Tactic

/-! The number of permanent moves is bounded by twice the highest level reached plus seven. A level can be entered only once enough leaves have been consumed at both ends. -/
@[expose] public section
noncomputable section
namespace DCH.OracleArray.ProbeTree.Junction
open Merger ProtectedSearch TreeSplitter
open scoped Classical

namespace Dynamic
variable {α : Type} {h : ℕ}

variable {n lo hi k cap spent : ℕ} {c : ProtectedColoring n} {row : ℕ → α}
  {s : Finger α} {t : Tape α} {test : α → Bool × Bool}

def Cost (k spent : ℕ) : Body α → Prop
  | .rise (h:=h) _ => h=k ∧ spent=k
  | .strip (h:=h) xs => spent+xs.length+h+1≤2*k+7
  | .down (h:=h) _ => spent+h+1≤2*k+7
  | .end_ => spent≤2*k+7

structure Ready (row : ℕ → α) (c : ProtectedColoring n) (lo hi k spent : ℕ)
    (s : Finger α) : Prop where
  valid : Valid c lo hi
  lower : 2^k ≤ lo+1
  upper : 2^k ≤ n-hi+1
  steps : Cost k spent s.body
  first : s.base=row lo
  seq : Fits row lo hi s.body.rows

def Resident (row : ℕ → α) (c : ProtectedColoring n) (cap spent : ℕ) (s : Finger α) :=
  ∃lo hi k,k≤cap ∧ Ready row c lo hi k spent s

def Bound (c : ProtectedColoring n) (cap : ℕ) :=
  ∀j u k,probe c.inspect j=.right → probe c.inspect u=.left →
    2^k≤j+1 → 2^k≤n-u+1 → k≤cap

def Sound (row : ℕ → α) (c : ProtectedColoring n) (cap spent : ℕ) : Signal α → Prop
  | .hit => ∃i,c.Uncolored i
  | .stop => ∀i,¬c.Uncolored i
  | .next q => Resident row c cap (spent+1) q

theorem Ready.shrink {d : ProtectedColoring n} (ok : Ready row c lo hi k spent s)
    (more : c.Shrinks d) : Ready row d lo hi k spent s :=
  ⟨ok.valid.shrinks more,ok.lower,ok.upper,ok.steps,ok.first,ok.seq⟩

theorem Ready.cheap (ok : Ready row c lo hi k spent s) : spent≤2*k+7 := by
  have := ok.steps
  cases eq : s.body <;> rw [eq,Cost] at this <;> omega

theorem Ready.restrict (ok : Ready row c lo hi k spent s) (short : k≤cap)
    {a b : ℕ} {u : Body α} (l : lo≤a) (r : b≤hi) (br : Valid c a b)
    (seq : Fits row a b u.rows) (cost : Cost k (spent+1) u) :
    Resident row c cap (spent+1) ⟨row a,u⟩ := by
  have := ok.lower
  have := ok.upper
  exact ⟨_,_,_,short,br,by omega,by omega,cost,rfl,seq⟩

theorem rule {p : α} {j : ℕ} {x : Finger α} {z : Unit → Signal α}
    (ok : t.Maps n row) (live : Marks n row test c) (start : Valid c lo hi)
    (seen : p=row j) (l : lo≤j) (r : j≤hi)
    (left : probe c.inspect j=.left → lo<j → Valid c lo j →
      Resident row c cap (spent+1) x)
    (right : probe c.inspect j=.right → j<hi → Valid c j hi →
      Sound row c cap spent (z ())) :
    Sound row c cap spent
      (match testPair test (p,t.next p) with
       | .found _ => .hit
       | .pause => .stop
       | .left => .next x
       | .right => z ()) := by
  have witness := probe_spec start l r
  rw [seen,marks_pair ok live (r.trans start.bounded)]
  cases e : probe c.inspect j with
  | found i => rw [e] at witness;exact ⟨i,witness.1⟩
  | suspend => rw [e] at witness;exact witness
  | left =>
    rw [e] at witness
    have low := witness.2
    exact left e witness.1 ⟨l,r.trans start.bounded,start.lower,
      low.upper.trans (Nat.sub_le _ _)⟩
  | right =>
    rw [e] at witness
    have high := witness.2
    exact right e witness.1 ⟨r,start.bounded,(Nat.le_succ _).trans high.lower,start.upper⟩

theorem binary {p : α} {j : ℕ} {x y : Finger α}
    (ok : t.Maps n row) (live : Marks n row test c) (start : Valid c lo hi)
    (seen : p=row j) (l : lo≤j) (r : j≤hi)
    (left : lo<j → Valid c lo j → Resident row c cap (spent+1) x)
    (right : j<hi → Valid c j hi → Resident row c cap (spent+1) y) :
    Sound row c cap spent (turn t test p x y) :=
  rule (z:=fun _ => .next y) ok live start seen l r (fun _ => left) (fun _ => right)

end Dynamic

end DCH.OracleArray.ProbeTree.Junction

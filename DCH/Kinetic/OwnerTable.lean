module

public import DCH.Kinetic.DeleteCredit

/-! Mutable owner fields of externally visible line handles. Promotions
traverse the historical handles from participating blocks and rewrite
their owner fields. Deleted handles stay dead during rewrites. -/

@[expose] public section

namespace DCH.Kinetic

open Tournament Cslib.Algorithms.Lean

abbrev Address := ℕ

structure Cell (h : ℕ) where
  line : Point
  slot : Route h
  live : Bool

abbrev OwnerTable (h : ℕ) := Address → Option (Cell h)

def retarget {h} (r : Route h) (tab : OwnerTable h) (a : Address) : OwnerTable h :=
  Function.update tab a ((tab a).map (fun old => {old with slot := r}))

def moveHandles {h} (r : Route h) (tab : OwnerTable h) : List Address → TimeM ℕ (OwnerTable h)
  | [] => ⟨tab,1⟩
  | a::rest => let z := moveHandles r (retarget r tab a) rest; ⟨z.ret,z.time+3⟩

theorem moveHandles_spec {h} (r : Route h) (tab : OwnerTable h) (xs : List Address) :
    let z := moveHandles r tab xs
    (∀ i, z.ret i = if i ∈ xs then (tab i).map (fun c => {c with slot := r}) else tab i) ∧
      z.time = 3*xs.length+1 := by
  induction xs generalizing tab with
  | nil => simp [moveHandles]
  | cons a xs ih =>
    obtain ⟨get,tm⟩ := ih (retarget r tab a)
    refine ⟨fun i => ?_,?_⟩
    · change (moveHandles r (retarget r tab a) xs).ret i = _
      rw [get]; by_cases e : i = a
      · subst i; cases ht : tab a <;> simp [retarget,ht]
      · simp [retarget,e]
    · change (moveHandles r (retarget r tab a) xs).time+3 = _
      rw [tm,List.length_cons,Nat.mul_add]

/-- Each leaf address identifies a line record. A block stores precisely the
historical leaf addresses which contributed to it, including dead records. -/
structure Directory (h : ℕ) where
  cells : OwnerTable h
  handles : Cache (List Address) h
  fresh : Address

def Directory.kill {h} (d : Directory h) (a : Address) : Directory h :=
  {d with cells := Function.update d.cells a ((d.cells a).map fun c => {c with live := false})}

def Directory.install {h} (d : Directory h) (rs : List (Route h)) (dest : Route h) (line : Point) :
    TimeM ℕ (Directory h) :=
  let old := rs.flatMap d.handles.get
  let moved := moveHandles dest d.cells old
  let tables := Function.update moved.ret d.fresh (some ⟨line,dest,true⟩)
  let cs := d.handles.install (fun _ => []) rs
  let pub := cs.ret.put dest (d.fresh::old)
  ⟨⟨tables,pub.ret,d.fresh+1⟩,moved.time+cs.time+pub.time+old.length+(h+2)*rs.length+3⟩

theorem Directory.install_spec {h} (d : Directory h) (rs : List (Route h)) (dest : Route h) (line : Point) :
    let old := rs.flatMap d.handles.get
    let out := d.install rs dest line
    out.ret.fresh = d.fresh+1 ∧ out.ret.cells d.fresh = some ⟨line,dest,true⟩ ∧
      (∀ i, i ≠ d.fresh → out.ret.cells i = if i ∈ old then (d.cells i).map (fun c => {c with slot := dest}) else d.cells i) ∧
      (∀ r, out.ret.handles.get r = if r=dest then d.fresh::old else if r ∈ rs then [] else d.handles.get r) ∧
      out.time = 4*old.length+(4*h+3)*rs.length+3*h+5 := by
  let old := rs.flatMap d.handles.get
  obtain ⟨cells,tm⟩ := moveHandles_spec dest d.cells old
  obtain ⟨gs,ts⟩ := d.handles.install_spec (fun _ => []) rs
  refine ⟨rfl,Function.update_self ..,fun i hi => (Function.update_of_ne hi ..).trans (cells i),?_,?_⟩
  · intro r; simp only [Directory.install,Cache.get_put,gs]
  · simp only [Directory.install,ts,Cache.put_time]
    change (moveHandles dest d.cells old).time+(3*h+1)*rs.length+(3*h+1)+old.length+(h+2)*rs.length+3 = 4*old.length+(4*h+3)*rs.length+3*h+5
    rw [tm]; ring

end DCH.Kinetic

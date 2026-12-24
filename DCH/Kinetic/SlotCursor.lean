module

public import DCH.Kinetic.LocatedWalk
public import DCH.Kinetic.ReadCarry

/-! Each representative's slot retains the private address returned by
its primary seek, together with its exact line and expiration. The two
field projections can be installed by one traversal of a product cache. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic

open Tournament Cslib.Algorithms.Lean

def SlotCursor {K} (P : Primary K) (k : K) : Option Record → Option ℕ → Prop
  | none, none => True
  | some r, some n => P.resident k (P.restore r.1 n) ∧ P.point (P.restore r.1 n) = r.1
  | _, _ => False

def cursorName {K} (P : Primary K) (k : K) (t : ℝ) :=
  (P.seekLocated k t).ret.map (fun r => P.name r.1)

theorem seek_cursor {K} (P : Primary K) (k : K) (t : ℝ) :
    SlotCursor P k (P.seek k t).ret (cursorName P k t) := by
  rw [←P.seek_location]
  unfold cursorName
  cases h : (P.seekLocated k t).ret with
  | none => trivial
  | some a =>
    change P.resident k (P.restore (P.point a.1) (P.name a.1)) ∧ P.point (P.restore (P.point a.1) (P.name a.1)) = _
    rw [P.restore_name]
    exact ⟨P.seek_resident k t a h,rfl⟩

def cursorPut {h} (c : Cache (Option ℕ) h) (rs : List (Route h)) (r : Route h) (a : Option ℕ) :=
  (((c.install (fun _ => none) rs).ret).put r a).ret

theorem cursorPut_get {h} (c : Cache (Option ℕ) h) (rs : List (Route h)) (r j : Route h) (a : Option ℕ) :
    (cursorPut c rs r a).get j = if j=r then a else if j ∈ rs then none else c.get j := by
  simp [cursorPut,Cache.get_put,(c.install_spec ..).1]

namespace Tournament

def Cache.zip {α β h} : Cache α h → Cache β h → Cache (α × β) h
  | .leaf a,.leaf b => .leaf (a,b)
  | .node a b,.node c d => .node (a.zip c) (b.zip d)

theorem Cache.zip_get {α β h} (a : Cache α h) (b : Cache β h) (r : Route h) :
    (a.zip b).get r = (a.get r,b.get r) := by
  induction r with
  | endPath => cases a; cases b; rfl
  | left r ih => cases a; cases b; apply ih
  | right r ih => cases a; cases b; apply ih

theorem Cache.zip_put {α β h} (a : Cache α h) (b : Cache β h) (r : Route h) (x : α) (y : β) :
    ((a.zip b).put r (x,y)).ret = (a.put r x).ret.zip (b.put r y).ret ∧
    ((a.zip b).put r (x,y)).time = (a.put r x).time := by
  refine ⟨?_,by simp [Cache.put_time]⟩
  induction r with
  | endPath => cases a; cases b; rfl
  | left r ih => cases a; cases b; simp only [Cache.zip,Cache.put]; rw [ih]
  | right r ih => cases a; cases b; simp only [Cache.zip,Cache.put]; rw [ih]

theorem Cache.zip_install {α β h} (a : Cache α h) (b : Cache β h) (xs : List (Route h))
    (f : Route h → α) (g : Route h → β) :
    ((a.zip b).install (fun i => (f i,g i)) xs).ret = (a.install f xs).ret.zip (b.install g xs).ret ∧
    ((a.zip b).install (fun i => (f i,g i)) xs).time = (a.install f xs).time := by
  refine ⟨?_,by simp [(Cache.install_spec ..).2]⟩
  induction xs generalizing a b with
  | nil => rfl
  | cons i xs ih =>
    simp only [Cache.install,TimeM.ret_bind]
    rw [(Cache.zip_put ..).1,ih]

end Tournament

theorem Snapshot.publish_here {K H D h} (P : Primary K) {A : Instance H D} {t : ℝ} (s : Snapshot A (some t) h)
    (rs : List (Route h)) (r : Route h) (k : K) :
    (s.publish P rs r k).1.records.get r = (P.seek k t).ret := by
  simp [Snapshot.publish,Snapshot.write,Cache.get_put]

end DCH.Kinetic

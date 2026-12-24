module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Hop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Forward
open TwoPhaseEngine TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

open FingerTree24Mut (Step)

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}


variable {a b : Loc} {east : Bool}

open FingerTree24Mut (Item Tree24Model)
variable {vs : List Loc} {xs : List Item} {o : Heap} {d : Span}

open Contact (Bank)
open GuardWindowBridge Schedule

open Cursor (along)
open Direct
variable {v q v' q' : Loc} {ys : List Loc}


private theorem signed (east : Bool) (τ : Params) (v : Loc) :
    Ribbon.col τ (!east) v = along east (v.eval τ) := by cases east <;> rfl

theorem skipped (surf : Ribbon.Surface x sd h τ T H)
    (east : Bool) (mem : q ∈ x.lane sd) (sh : q.shortcut = some i) :
    ∃ u ∈ x.lane sd, Ribbon.Exposed (x.lane sd) u ∧
      along east (q.eval τ) < along east (u.eval τ) ∧
      (∃ l r, ∀ y ∈ x.lane sd, Ribbon.Exposed (x.lane sd) y →
        along east (q.eval τ) ≤ along east (y.eval τ) →
        y = l ∨ y = r ∨ along east (u.eval τ) ≤ along east (y.eval τ)) ∧
      ∃ cut cache, h.lookup i = some cut ∧ cut (if east then 9 else 8) = .ptr u.cache ∧
        h.lookup u.cache = some cache ∧ cache 6 = .ptr u.addr := by
  obtain ⟨k,mk,rfl⟩ := surf.lane.pin.owner q mem i sh
  obtain ⟨a,l,r,b,run⟩ := surf.run (!east) mk
  obtain ⟨lo,hi⟩ := (run.scope _ mem).mp sh
  obtain ⟨_,lk,_,_,_,ptr⟩ := surf.lane.cache _ run.last.mem.2
  obtain ⟨cut,rd,left,right⟩ := run.row
  refine ⟨b,run.last.mem.2,run.guards.2,by simpa only [signed] using hi,⟨l,r,?_⟩,_,
    _,rd,?_,lk,ptr⟩
  · intro y my op le
    rw [←signed,←signed] at le
    rw [←signed,←signed]
    by_cases h : Ribbon.col τ (!east) b ≤ Ribbon.col τ (!east) y
    · exact .inr (.inr h)
    rcases run.outside surf my ((run.scope y my).mpr ⟨lo.trans_le le,lt_of_not_ge h⟩) op
      with rfl|rfl
    · exact .inl rfl
    exact .inr (.inl rfl)
  cases east
  · exact left
  exact right

theorem landed (surf : Ribbon.Surface x sd h τ T H)
    (mem : v ∈ x.lane sd) (addr : v.addr = v'.addr) (hop : Cursor.Hop h east v' q') :
    ∃ q ∈ x.lane sd, q.addr = q'.addr ∧ Ribbon.Exposed (x.lane sd) q ∧
      along east (v.eval τ) ≤ along east (q.eval τ) ∧
      ∃ l r, ∀ y ∈ x.lane sd, Ribbon.Exposed (x.lane sd) y → along east (v.eval τ) < along east (y.eval τ) →
        y = l ∨ y = r ∨ along east (q.eval τ) ≤ along east (y.eval τ) := by
  have lane := surf.lane
  obtain ⟨row,lk,go⟩ := hop
  obtain ⟨r,read,step⟩ := peek lane east mem
  rw [addr,lk] at read
  obtain rfl := Option.some.inj read
  rcases step with ⟨nil,last⟩ | ⟨u,mu,to_,adj,cur,first,next⟩
  · rw [nil] at go
    rcases go with ⟨_,rfl⟩|⟨_,_,bad,_⟩
    · refine ⟨v,mem,addr,?_,le_rfl,v,v,fun _ _ _ lt => .inr (.inr lt.le)⟩
      cases split : v.shortcut with
      | none => exact .inl split
      | some i =>
        obtain ⟨u,mu,_,lt,_⟩ := skipped surf east mem split
        exact (lt.not_ge (last _ mu)).elim
    contradiction
  rw [to_] at go
  rcases go with ⟨bad,_⟩|⟨j,r,bj,read,path⟩
  · contradiction
  obtain rfl := Word.ptr.inj bj
  obtain ⟨pre,post,split⟩ := List.append_of_mem mu
  obtain ⟨_,ru,_,_,_,own⟩ := lane.pin.links _ _ _ split
  obtain rfl := Option.some.inj (read.symm.trans ru)
  have nd : (x.lane sd).Nodup :=
    (increasing lane).imp (fun lt eq => lt.ne (congrArg (fun v : Loc => (v.eval τ).1) eq))
  have tag := adj.elim (fun a => own.left nd a) (fun a => own.right nd a)
  cases sh : u.shortcut with
  | none =>
    have own := own.clear sh
    rw [sh] at own
    rcases path with ⟨_,eq⟩|⟨_,_,_,_,bad,_⟩
    · exact ⟨u,mu,eq,.inl sh,first.le,u,u,fun y my _ lt => .inr (.inr (next _ my lt))⟩
    change _ = Word.nil at own
    rcases bad with bad|⟨bad,_⟩ <;> rw [own] at bad <;> contradiction
  | some i =>
    rw [sh] at tag
    rcases path with ⟨bad,_⟩|⟨j,c,k,r,eq,m,guard,m',back⟩
    · rcases tag with tag|⟨tag,_⟩ <;> rw [tag] at bad <;> contradiction
    have eq : i = j := by
      rcases tag with tag|⟨tag,_,same⟩
      · rcases eq with eq|⟨eq,_⟩
        · exact Word.ptr.inj (tag.symm.trans eq)
        rw [tag] at eq; contradiction
      rcases eq with eq|⟨_,eq⟩
      · rw [tag] at eq; contradiction
      rcases cur with cur|⟨cur,_⟩
      · rw [cur,same] at eq; exact Word.ptr.inj eq
      rw [cur] at eq; contradiction
    subst j
    obtain ⟨u',mu',cl,lt,⟨a,b,bnd⟩,cut,cache,rc,pc,lk',ptr⟩ := skipped surf east mu sh
    obtain rfl := Option.some.inj (m.symm.trans rc)
    obtain rfl := Word.ptr.inj (pc.symm.trans guard)
    obtain rfl := Option.some.inj (m'.symm.trans lk')
    exact ⟨_,mu',Word.ptr.inj (ptr.symm.trans back),cl,(first.trans lt).le,a,b,
      fun y my clear l => bnd _ my clear (next _ my l)⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward

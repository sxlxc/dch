module
public import DCH.Unified.Merger.ColumnRay.Bank
public import DCH.Unified.Merger.DisjointCoreTwoPhase.SweptColumns
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open scoped Classical
open DisjointCoreFront CertRefine PerturbCmp SymbolicApply DisjointCoreCreate.Anchors
open DisjointCoreTwoPhase.Scan

def Oriented (x : Data) (side : Bool) (a b : Loc) :=
  x.segment side a a b ∨ ∃ k ∈ x.cuts side, k.left = a ∧ k.right = b

variable {x : Data} {f h : Rows} {sd back : Bool} {a b : Loc} {row : Record}
  {τ : Params} {d : Line} {start stop : Word} {vs : List TaggedPoint}
  {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}

theorem adjacent (live : Direct.Live x f sd)
    (inj : Set.InjOn Loc.addr {v | v ∈ x.lane sd})
    (ma : a ∈ x.lane sd) (mb : b ∈ x.lane sd) (rd : f.lookup a.addr = some row)
    (n : row (if back then 1 else 3) = .ptr b.addr) :
    if back then Oriented x sd a b else Oriented x sd b a := by
  obtain ⟨xs,ys,e⟩ := List.append_of_mem ma
  obtain ⟨_,lk,right,_,left,_⟩ := live.row e
  obtain rfl := Option.some.inj (lk.symm.trans rd)
  cases back
  · rw [show (if false then 1 else 3 : Fin 10) = 3 from rfl,left] at n
    cases xs using List.reverseRecOn with
    | nil => contradiction
    | append_singleton xs y =>
      have p : y.addr = b.addr := by simpa [Direct.last,DCH.Unified.JoinDelete.optPtr] using n
      have same := inj (x₁:=y) (by change y ∈ x.lane sd;simp [e]) mb p
      subst y
      exact .inl ⟨rfl,xs,ys,by simpa using e⟩
  rw [show (if true then 1 else 3 : Fin 10) = 1 from rfl,right] at n
  cases ys with
  | nil => contradiction
  | cons y ys =>
    have same := inj (x₁:=y) (by change y ∈ x.lane sd;simp [e]) mb (Word.ptr.inj n)
    subst y
    exact .inl ⟨rfl,xs,ys,e⟩

theorem incidentBracket {u : Loc} (al : Aligned τ f back d vs (x.lane sd) c)
    (mem : u ∈ x.lane sd ∨ TaggedPointRow f u.cache u.point) (neg : side d u = false)
    (link : Incident f back u a b) {pre post} (eq : vs = pre ++ u.point::post)
    (all : ∀ w ∈ pre, strictlyAbove w (rayLine d) = true) :
    Scan.Bracket τ back d a (some b) c := by
  obtain ⟨sa,sv,order,front⟩ := al.pieces u mem neg _ _ link
  obtain ⟨y,e,prior⟩ := order pre post eq
  have pos : side d y = true := prior.elim (all _) id
  refine ⟨sa,sv,?_,front⟩
  cases back <;> simp only [Bool.false_eq_true,ite_true,ite_false,Prod.mk.injEq] at e <;>
    simp [e.1,e.2,neg,pos]

theorem located (live : Direct.Live x f sd) (inj : Set.InjOn Loc.addr {v | v ∈ x.lane sd})
    (al : Aligned τ f back d vs (x.lane sd) c) (path : Path f back stop start vs)
    (inc : Seed.Contains f h) (onLane : On (x.lane sd) start)
    (wall : ∀ v ∈ x.lane sd, ∀ r, f.lookup v.addr = some r → r (link back) = stop → r 7 = .nil) :
    ∃ a b, Hit f back (lastAt h back (rayLine d) vs start .nil) (exit (rayLine d) vs .nil) a b ∧
      (∀ y ∈ b, Oriented x sd a y) ∧ Scan.Bracket τ back d a b c := by
  have data := al.data
  obtain ⟨i,r,j,v,k,on_,rd,p,t,m,e,end_,pre,post,eq,all,done_⟩ :=
    last_read onLane data.move path inc al.nonempty d .nil .nil
  rcases on_ with bad|⟨u,hu,hu'⟩
  · contradiction
  obtain rfl := Word.ptr.inj hu'
  rw [k,e]
  cases p with
  | masked tag _ => exact (data.exposed _ hu _ rd tag).elim
  | vertex plain cache =>
    obtain rfl := Word.ptr.inj (cache.symm.trans (data.cache u hu _ rd))
    obtain rfl := (cache_eq (x:=u) ⟨_,data.point u hu,rfl,rfl,rfl⟩ t).symm
    cases bit : strictlyAbove u.point (rayLine d)
    · obtain ⟨y,hy,n,_,d',lk⟩ := data.approach u hu _ rd plain m
      have pay := data.cache y hy _ lk
      have adj := adjacent (back:=back) live inj hu hy rd n
      cases back
      · exact ⟨y,some u,.edge rd cache plain n lk pay rfl,by simpa using adj,
          incidentBracket al (.inl hu) bit (.plain rd plain n lk pay rfl) eq all⟩
      exact ⟨u,some y,.edge rd cache plain n lk pay rfl,by simpa using adj,
        incidentBracket al (.inl hu) bit (.plain rd plain n lk pay rfl) eq all⟩
    exact ⟨u,none,.wall rd cache,by simp,al.accurate u hu,bit,
      al.extreme u hu (by rw [eq,done_ bit];simp) bit⟩
  | @shortcut n row own cut pay =>
    have ptr : u.shortcut = some n := by
      have val := (live.fields hu rd).2.2.2.symm.trans own
      cases e : u.shortcut <;> simp [e,DCH.Unified.JoinDelete.optPtr] at val ⊢
      exact val
    obtain ⟨z,hz,rfl⟩ := live.owner u hu n ptr
    obtain ⟨before,w,lk⟩ := live.cut z hz
    obtain rfl := Option.some.inj (cut.symm.trans lk)
    let y := if back then z.left else z.right
    have hy : TaggedPointRow f y.cache y.point := by
      obtain ⟨l,r'⟩ := live.definitions z hz
      unfold y;split
      · exact ⟨_,l,rfl,rfl,rfl⟩
      exact ⟨_,r',rfl,rfl,rfl⟩
    have key : cutRow z before w (RayBit.far back) = .ptr y.cache := by cases back <;> rfl
    obtain rfl := Word.ptr.inj (pay.symm.trans key)
    obtain rfl := (cache_eq (x:=y) hy t).symm
    have bit : strictlyAbove y.point (rayLine d) = false := by
      apply Bool.eq_false_iff.mpr
      intro pos
      have bad := (wall u hu _ rd (end_ pos)).symm.trans own
      contradiction
    rw [bit]
    exact ⟨z.left,some z.right,.cut rd own lk,by simpa using
      (show Oriented x sd z.left z.right from .inr ⟨z,hz,rfl,rfl⟩),
      incidentBracket al (.inr hy) bit (.shortcut lk rfl) eq all⟩

end DCH.Unified.Merger.ColumnRay

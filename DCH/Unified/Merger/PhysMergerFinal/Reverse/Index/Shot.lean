module
public import DCH.Unified.Merger.TwoPhaseEngine.RefineLoop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Index
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion CertRefine
open DCH.Unified.JoinDelete Cleanup

open Refine MergerCharges
open FingerTree24Mut (Step)
variable {S T U : Finset Point} {H : Finset Shortcut} {W : EdgeWindows S U}
  {x : Data} {sd : Bool} {τ : Params} {s t u : State} {g h f base : Heap} {w : Word}
  {n k limit m fuel cost i : ℕ} {j : Refine.Job S T H} {js : List (Refine.Job S T H)}
  {l r : ColumnRay.Shot} {c : PointCertificate S T H} {z : SiteData}
  {q : PayloadQuery j.state j.a j.d} {v : ColumnRay.Window}
  {ls rs : List Loc} {lo hi : Line}

/-- The two fields of the pivot's cache used during reverse refinement. -/
def Stored (h : Heap) (i : ℕ) (left right : Word) :=
  ∃ row, h.lookup i = some row ∧ row 4 = left ∧ row 5 = right

def AtVertex (x : Data) (sd : Bool) (τ : Params) (T : Finset Point) (H : Finset Shortcut)
    (h : Heap) (p : Loc) :=
  ∀ win : ColumnRay.Window, win.l ∈ x.lane sd → win.r ∈ x.lane sd →
    Adjacent (ClippedChain T H) (win.l.eval τ) (win.r.eval τ) →
    Exact.Bracket τ win (p.eval τ) → Stored h p.cache (.ptr win.l.cache) (.ptr win.r.cache)

def Table (x : Data) (sd : Bool) (τ : Params) (h : Heap) (js : List (Refine.Job S T H)) :=
  ∀ j ∈ js, ∀ p ∈ j.z.inner, AtVertex x (!sd) τ T H h p

theorem Table.children {a b : SiteData} (tab : Table x sd τ f (j::js))
    (fork : Fork s t j w g n i l r)
    (west : Written h l true a) (east : Written h r false b)
    (d : i < j.state.rows.size) :
    Table x sd τ f (eastJob j c i d b :: westJob j c i d a :: js) := by
  obtain ⟨_,_,_,br,_⟩ := fork
  obtain ⟨⟨_,_,_,rfl⟩,_⟩ := west
  obtain ⟨⟨_,_,_,rfl⟩,_⟩ := east
  intro e m p hp
  rcases List.mem_cons.mp m with rfl|m
  · change p ∈ r.site.inner at hp
    rw [br.xr] at hp
    exact tab j List.mem_cons_self _ (List.mem_of_mem_drop hp)
  rcases List.mem_cons.mp m with rfl|m
  · change p ∈ l.site.inner at hp
    rw [br.xl] at hp
    exact tab j List.mem_cons_self _ (List.mem_of_mem_take hp)
  exact tab _ (.tail _ m) p hp

def launch : Step R_tp 10 := .seqList [
  .copy (port 0) (high 10), .read (port 0) 9 (high 11),
  .read (port 0) 3 (port 1), .read (port 1) 1 (high 6),
  .read (high 6) 4 (high 13),.read (high 6) 5 (high 12)]

def shoot : Machine :=
  .seq (port 27) (launch.toRoutine (port 27)) (Wing.shootGuarded true)

def fire : Refine.Code := Banks.feed (.skip _ _) (RegisterMap.program shoot rayBank)
  (port 0) (rayBank (port 0))

theorem launch_runs (br : Branch z u t g i l r)
    (hp : s.heap = t.heap) (head : s.reg (port 0) = .ptr l.site.addr)
    (at_ : Stored t.heap (l.bound true).vertex.cache (.ptr v.l.cache) (.ptr v.r.cache)) :
    ∃ y, (launch.toRoutine (port 27)).Runs s y 11 s.size ∧ y.heap = t.heap ∧
      bankRegs y 10 = .ptr l.site.addr ∧ bankRegs y 11 = .ptr r.site.addr ∧
      bankRegs y 13 = .ptr v.l.cache ∧ bankRegs y 12 = .ptr v.r.cache := by
  obtain ⟨row,rd,left,right⟩ := at_
  have hdr := br.left.site
  have bd := br.left.bound
  have link : l.work = .ptr r.site.addr := by
    have h := br.link
    rw [field,hdr] at h
    exact h
  have h3 : l.header l.l l.r 3 = .ptr (l.bound true).addr := rfl
  have h9 : l.header l.l l.r 9 = .ptr r.site.addr := link
  let w := Word.ptr (l.bound true).vertex.cache
  have h1 : boundRow (l.bound true) l.stop 1 = w := rfl
  let a := ((s.put (high 10) (.ptr l.site.addr)).put (high 11) (.ptr r.site.addr)).put
    (port 1) (.ptr (l.bound true).addr)
  let y := ((a.put (high 6) w).put (high 13) (.ptr v.l.cache)).put (high 12) (.ptr v.r.cache)
  have ne (i j : Fin 32) : high i ≠ port j := apart _ _
  have ev : launch.exec s = some y := by
    simp (disch := first | exact ne _ _ | exact (ne _ _).symm |
      apply Exact.high_ne;decide | apply Fusion.ports;decide)
      [launch,Step.seqList,Step.exec,Store.put,head,hp,hdr,bd,h3,h9,h1,rd,left,right,y,a,w]
  refine ⟨y,(Step.sound _ _ ev).1,hp,?_⟩
  change y.reg (high 10) = _ ∧ y.reg (high 11) = _ ∧
    y.reg (high 13) = _ ∧ y.reg (high 12) = _
  simp (disch := first | exact ne _ _ | apply Exact.high_ne;decide) [y,a,Store.put]

theorem shoot_runs (br : Branch z u t g i l r)
    (hp : s.heap = t.heap) (head : s.reg (port 0) = .ptr l.site.addr)
    (at_ : Stored t.heap (l.bound true).vertex.cache (.ptr v.l.cache) (.ptr v.r.cache))
    (pair : Wing.ThroughPair x sd τ f t.heap c l r v ls rs lo hi)
    (ml : v.l ∈ x.lane sd) (mr : v.r ∈ x.lane sd)
    (adj : Adjacent (ClippedChain T H) (v.l.eval τ) (v.r.eval τ))
    (hit : Exact.Bracket τ v c.origin) (price : ls.length + rs.length ≤ n) :
    ∃ y, shoot.Runs s y (rayCost n) s.size ∧ Landed x sd τ c t.heap l r y.heap ∧
      Guarded x sd τ c l r y.heap ∧ y.heap.lookup l.line.addr = some (lineRow lo) ∧
      y.heap.lookup r.line.addr = some (lineRow hi) := by
  obtain ⟨a,one,eq,ha,hb,pl,pr⟩ := launch_runs br hp head at_
  rw [←eq] at pair
  obtain ⟨y,k,mid,two,_,cl,cr,keys,_,dl,dr,guards,wl,wr,cost⟩ :=
    Wing.shootGuarded_runs (east:=true) pair ha hb pl pr
  rw [eq] at cl keys
  refine ⟨y,(Routine.seq_runs (port 27) one two).mono ?_
    (max_le le_rfl one.output_size),⟨⟨mid,cl,cr⟩,keys,dl,dr⟩,
    ⟨v,guards,ml,mr,adj,hit⟩,wl,wr⟩
  have cap := Nat.mul_le_mul_left C_slice (Nat.add_le_add_right price 8)
  simp only [Refine.rayCost,Nat.mul_add] at cost cap ⊢;omega

theorem fire_runs (fork : Fork s t j w g n i l r) (a : Scratch)
    (at_ : Stored t.heap (l.bound true).vertex.cache (.ptr v.l.cache) (.ptr v.r.cache))
    (pair : Wing.ThroughPair x sd τ f t.heap c l r v ls rs lo hi)
    (ml : v.l ∈ x.lane sd) (mr : v.r ∈ x.lane sd)
    (adj : Adjacent (ClippedChain T H) (v.l.eval τ) (v.r.eval τ))
    (hit : Exact.Bracket τ v c.origin) (price : ls.length + rs.length ≤ k) :
    ∃ y : State, ∃ b : Scratch, fire.Runs (packed t a) (packed y b) (3+rayCost k) t.size ∧
      y.reg = t.reg ∧ Landed x sd τ c t.heap l r y.heap ∧ Guarded x sd τ c l r y.heap ∧
      y.heap.lookup l.line.addr = some (lineRow lo) ∧ y.heap.lookup r.line.addr = some (lineRow hi) := by
  obtain ⟨u,_,_,br,_⟩ := fork
  let start := Store.put (⟨a,t.heap⟩ : Store (R_win+R_tp) 10) (rayBank (port 0)) (t.reg (port 0))
  have hd : (RegisterMap.gather rayBank start).reg (port 0) = .ptr l.site.addr := by
    simp only [RegisterMap.gather,Function.comp_apply,start,Store.put,Function.update_self]
    exact br.head
  obtain ⟨v,go,out⟩ := shoot_runs (s:=RegisterMap.gather rayBank start) br rfl hd at_ pair ml mr adj hit price
  have step := RegisterMap.runs shoot rayBank start.reg go
  rw [RegisterMap.store_gather] at step
  have call := Banks.feed_runs (port 0) (rayBank (port 0)) (Routine.skip_runs t) step
  exact ⟨⟨t.reg,v.heap⟩,_,call.mono (by omega) (max_le le_rfl (max_le le_rfl le_rfl)),rfl,out⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Index

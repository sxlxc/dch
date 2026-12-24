module
public import DCH.Unified.Merger.TwoPhaseEngine.Ribbon.Road
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Index.Sweep
import Mathlib.Tactic

/-! Record the two neighbouring representatives bracketing each pivot. Cache scratch fields do not change the relevant walk. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Marked
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion CertRefine
open DCH.Unified.JoinDelete Cleanup
open Refine MergerCharges
open FingerTree24Mut (Step)
open SymbolicApply
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
variable {f g u o base h : Heap} {i n : ℕ} {r : TieBookWrapper.Row}
    {ptr stop next : Word} {s t : State} {low mid up : ℝ}
    {x : Data} {sd : Bool} {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
    {w : Loc} {loc : Point → Loc} {vs : List Loc} {z : Point}
    {j : Refine.Job S T H} {js : List (Refine.Job S T H)}

open Index

theorem road_safe (safe : Safe f g) (path : Ribbon.Road true T H τ f loc) :
    Ribbon.Road true T H τ g loc := by
  refine ⟨path.eval,fun _ m => safe.tag (path.cache _ m),?_⟩
  intro a b arc
  obtain ⟨_,r,c,addr,d,route⟩ := path.edge _ _ arc
  obtain ⟨_,cc,eq,_⟩ := safe.read c
  obtain ⟨r',rd,eq',_⟩ := safe.read d
  have move : Ribbon.DirectHop f true r (loc b) → Ribbon.DirectHop g true r' (loc b) := by
    rintro ⟨_,_,ln,lk,cb⟩
    obtain ⟨_,rb,q,_⟩ := safe.read lk
    exact ⟨_,_,(eq' _ (by decide) (by decide)).trans ln,rb,(q _ (by decide) (by decide)).trans cb⟩
  refine ⟨_,_,cc,(eq _ (by decide) (by decide)).trans addr,rd,?_⟩
  rcases route with ⟨nil,dir⟩|⟨i,p,hit,⟨_,_,_,_,_,_,_,rc,t,q,k,j,l,w,m⟩,fin⟩
  · exact .inl ⟨(eq' _ (by decide) (by decide)).trans nil,move dir⟩
  obtain ⟨_,r₁,e₁,_⟩ := safe.read rc
  obtain ⟨_,r₂,e₂,_⟩ := safe.read q
  obtain ⟨_,r₃,e₃,_⟩ := safe.read j
  obtain ⟨_,r₄,e₄,_⟩ := safe.read w
  refine .inr ⟨_,p,(eq' _ (by decide) (by decide)).trans hit,⟨_,_,_,_,_,_,_,r₁,
    (e₁ _ (by decide) (by decide)).trans t,r₂,(e₂ _ (by decide) (by decide)).trans k,r₃,
    (e₃ _ (by decide) (by decide)).trans l,r₄,(e₄ _ (by decide) (by decide)).trans m⟩,
    fin.imp (fun q => ⟨q.1,move q.2⟩) id⟩

theorem recordPair (path : Ribbon.Road true T H τ g loc)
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
    obtain ⟨left,right⟩ := Ribbon.located_caches path found edge (inv _ ml) (inv _ mr) br
    refine ⟨_,Finmap.lookup_insert _,?_,?_⟩
    · simp (disch := first | exact apart _ _ | exact (apart _ _).symm | apply Exact.high_ne; decide | apply Fusion.ports; decide | decide) [Index.mark];exact left
    simp [Index.mark];exact right
  refine ⟨t,h,go,cont,track,?_,cur⟩
  intro v cv prior win ml mr edge br
  by_cases e : v.cache = w.cache
  · have same := Scan.cache_eq (cache_tag cache) (v:=v.point) (by rw [←e];exact cache_tag cv)
    rw [e]
    exact cur win ml mr edge (by simpa only [Loc.eval,same] using br)
  obtain ⟨_,lk,rest⟩ := prior win ml mr edge br
  exact ⟨_,(Finmap.lookup_insert_of_ne _ e).trans lk,rest⟩
structure RouteMap (x : Data) (sd : Bool) (τ : Params) (T : Finset Point) (H : Finset Shortcut)
    (f : Heap) (loc : Point → Loc) : Prop where
  path : Ribbon.Road true T H τ f loc
  inv : ∀ v ∈ x.lane (!sd), loc (v.eval τ) = v
  signs : ∀ v ∈ x.lane sd, ∀ z ∈ ClippedChain T H, Exact.XSign true (Exact.point v) τ (loc z)
  cache : ∀ v ∈ x.lane sd, Access.Cache f v

theorem tight_next (path : Ribbon.Road true T H τ f loc)
    (found : Wing.Found true T H τ loc w s) :
    ∃ z, Tight T H z (w.eval τ).1 ∧ bankRegs s 13 = .ptr (loc z).cache := by
  obtain ⟨l,r,edge,hit,p,_⟩ := found
  have left : ((loc l).eval τ).1 ≤ _ := hit.left
  have right : _ < ((loc r).eval τ).1 := hit.right
  rw [path.eval _ edge.1] at left
  rw [path.eval _ edge.2.1] at right
  refine ⟨l,⟨edge.1,left,?_⟩,p⟩
  intro q m lt
  exact right.trans_le (edge.2.2.2 q (by
    simpa only [ClippedChain,upperVertices,discretize_exact] using mem_upperChain.mp m) lt)

def processPivot : Machine := .seq (port 27) (loadPoint.toRoutine (port 27))
  (.seq (port 27) Ribbon.ride (push.toRoutine (port 27)))

def pivotCost := 36 + 2*Ribbon.unitCost

theorem processPivot_runs (map : RouteMap x sd τ T H f loc) (read : Fields f w next)
    (tr : Track f base o s g n) (start : bankRegs s 1 = .ptr w.addr)
    (zero : bankRegs s 15 = .nil) (at_ : bankRegs s 12 = .ptr (loc z).cache)
    (tight : Tight T H z low) (west : low ≤ (w.eval τ).1)
    (mem : w ∈ x.lane sd) (dom : InnerSpan (UpperChain T) (w.eval τ).1) :
    ∃ t h y, processPivot.Runs s t (pivotCost-2+Ribbon.unitCost*volume T H low (w.eval τ).1) (s.size+1) ∧
      Track f base o t h (n+1) ∧ Retains x (!sd) τ T H f g h ∧ AtVertex x (!sd) τ T H h w ∧
      Tight T H y (w.eval τ).1 ∧ bankRegs t 12 = .ptr (loc y).cache ∧
      bankRegs t 0 = bankRegs s 0 ∧ bankRegs t 1 = next ∧ bankRegs t 2 = bankRegs s 2 ∧
      bankRegs t 15 = .nil := by
  obtain ⟨v,one,tv,cur,a,b,c⟩ := loadPoint_runs read tr start zero at_
  have path := road_safe tr.safe map.path
  have cache := map.cache w mem
  have ca := cache_tag (tr.safe.cache cache)
  have ready : (Exact.point w).ready g := ⟨ca,ca,ca,ca⟩
  obtain ⟨u,two,keep,found,_⟩ := Ribbon.ride_runs path ready (map.signs _ mem) dom
    tv.inc cur tight.1 (tight.2.1.trans west) (Wing.cursor_budget T H _ _)
  have tu : Track f base o u g n := tv.move keep.1 (keep.2 _ (by decide) (by decide))
  obtain ⟨t,h,three,⟨d,e,j,k,l⟩,tt,rt,atV⟩ :=
    recordPair path map.inv found tu cache ((keep.2 _ (by decide) (by decide)).trans cur.2.2.1)
  obtain ⟨y,ty,pos⟩ := tight_next path found
  refine ⟨t,h,y,(Routine.seq_runs (port 27) one (Routine.seq_runs (port 27) two three)).mono ?_ ?_,
    tt,rt,atV,ty,l.trans pos,d.trans ((keep.2 _ (by decide) (by decide)).trans a),
    e.trans ((keep.2 _ (by decide) (by decide)).trans b),
    j.trans ((keep.2 _ (by decide) (by decide)).trans c),
    k.trans ((keep.2 _ (by decide) (by decide)).trans cur.2.1)⟩
  · have le := Nat.mul_le_mul_left Ribbon.unitCost (tight_price tight (w.eval τ).1)
    simp only [volume,pivotCost,Nat.mul_add] at le ⊢
    omega
  have := one.output_size
  have := two.output_size
  omega

def across := repeatWhileNeq (high 1) (high 2) (port 27) processPivot

def pivotCharge (T : Finset Point) (H : Finset Shortcut) (low up : ℝ) (m : ℕ) :=
  m * pivotCost + Ribbon.unitCost * volume T H low up + 1

theorem across_runs (map : RouteMap x sd τ T H f loc) (span : Span f stop ptr vs)
    (tr : Track f base o s g n) (start : bankRegs s 1 = ptr) (end_ : bankRegs s 2 = stop)
    (zero : bankRegs s 15 = .nil) (at_ : bankRegs s 12 = .ptr (loc z).cache)
    (tight : Tight T H z low)
    (ord : vs.Pairwise (fun p q => (p.eval τ).1 < (q.eval τ).1))
    (mem : vs ⊆ x.lane sd) (inside : ∀ w ∈ vs, (w.eval τ).1 ∈ Set.Icc low up)
    (dom : ∀ w ∈ vs, InnerSpan (UpperChain T) (w.eval τ).1) :
    ∃ t h, across.Runs s t (pivotCharge T H low up vs.length) (s.size+vs.length) ∧
      Track f base o t h (n+vs.length) ∧ Retains x (!sd) τ T H f g h ∧
      (∀ w ∈ vs, AtVertex x (!sd) τ T H h w) ∧ bankRegs t 0 = bankRegs s 0 ∧
      bankRegs t 15 = .nil := by
  induction span generalizing s g n z low with
  | nil =>
    have eq : s.reg (high 1) = s.reg (high 2) := start.trans end_.symm
    exact ⟨s,g,(whileNeq_done (g:=port 27) (body:=processPivot) eq).mono
      (by unfold pivotCharge;omega) le_rfl,tr,fun _ _ hit => hit,by simp,rfl,zero⟩
  | @cons v next vs read diff _ ih =>
    have cv : v ∈ x.lane sd := mem List.mem_cons_self
    have cv' := map.cache _ cv
    have hv := inside v List.mem_cons_self
    obtain ⟨u,k,y,one,tu,rt,av,ty,py,head,cur,tail,nil⟩ :=
      processPivot_runs map read tr start zero at_ tight hv.1 cv (dom _ List.mem_cons_self)
    obtain ⟨lt,sorted⟩ := List.pairwise_cons.mp ord
    obtain ⟨t,h,two,tt,run,done,eq,zero'⟩ := ih tu cur (tail.trans end_) nil py ty sorted
      (fun _ m => mem (.tail _ m))
      (fun w m => ⟨(lt w m).le,(inside w (.tail _ m)).2⟩) (fun w m => dom w (.tail _ m))
    have ne : s.reg (high 1) ≠ s.reg (high 2) := fun e => diff (start.symm.trans (e.trans end_))
    refine ⟨t,h,(whileNeq_step ne one two).mono ?_ ?_,?_,rt.trans run,?_,eq.trans head,zero'⟩
    · have pay := Nat.mul_le_mul_left Ribbon.unitCost (Historical.column_split
        (UpperChain (discretize T H)) hv.1 hv.2)
      have pos : 2 ≤ pivotCost := by unfold pivotCost;omega
      simp only [pivotCharge,List.length_cons,Nat.succ_mul,volume,Nat.mul_add] at pay ⊢
      omega
    · have := one.output_size
      simp only [List.length_cons]
      omega
    · rw [List.length_cons,show n + (vs.length + 1) = n + 1 + vs.length by omega]
      exact tt
    intro w m
    rcases List.mem_cons.mp m with rfl|m
    · exact run _ cv' av
    exact done _ m

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Marked

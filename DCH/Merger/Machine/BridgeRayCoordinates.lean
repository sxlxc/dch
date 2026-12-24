module

public import DCH.Merger.Machine.BridgeRayBirth

/-! Compute an exact, positive-denominator coordinate pair for a virtual
equality from its incident source edge and the other source's tip.
Two different supports may represent the same old ray equality. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RayScan
open PointerMachine FingerTree.Code SourceSplice CertificateDifference Overlay
open scoped Classical

structure Homogeneous where
  x : ℝ
  y : ℝ
  d : ℝ

def Homogeneous.At (h : Homogeneous) (p : Point) := 0<h.d ∧ h.x=p.1*h.d ∧ h.y=p.2*h.d
def Homogeneous.samePoint (a b : Homogeneous) := a.x*b.d=b.x*a.d ∧ a.y*b.d=b.y*a.d

theorem Homogeneous.samePoint_iff {a b : Homogeneous} {p q : Point} (pa : a.At p) (pb : b.At q) :
    a.samePoint b ↔ p=q := by
  simp only [samePoint,pa.2.1,pb.2.1,pa.2.2,pb.2.2,mul_assoc,mul_comm b.d a.d,
    mul_left_inj' (mul_pos pa.1 pb.1).ne',Prod.ext_iff]

def encode (a b tip : Cell) : Homogeneous :=
  let d := b.point.1-a.point.1
  ⟨tip.point.1*d,a.point.2*d+(b.point.2-a.point.2)*(tip.point.1-a.point.1),d⟩

theorem encode_valid {a b tip : Cell} (inc : a.point.1<b.point.1) : (encode a b tip).At (ordinate a b tip) := by
  refine ⟨sub_pos.mpr inc,rfl,?_⟩
  dsimp [encode,ordinate,edgeHeight,edgeSlope]
  field_simp [sub_ne_zero.mpr inc.ne']

def coordinates (a b tip : Cell) : Fin 6→Cell := ![a,b,tip,a,a,a]

def marshal : Code := .seq (assign (.copy 22 10)) <| .seq (assign (.copy 23 11)) <| .seq (assign (.copy 36 12)) <|
  .seq (assign (.copy 22 13)) <| .seq (assign (.copy 22 14)) <| .seq (assign (.copy 22 15)) (set 4 0)

def xNum := mul lp.1 (edx px qx)
def yNum := add (mul px.2 (edx px qx)) (mul (edy px qx) (sub lp.1 px.1))
def magnitude := edx px qx

def rayCoordinates : Code := .seq marshal <| .seq sample <| .seq (evaluation xNum 30)
  (.seq (evaluation yNum 31) (evaluation magnitude 32))

theorem ray_coordinates (s : Mem) (a b tip : Cell)
    (pa : s.reg 22=.ptr a.addr) (pb : s.reg 23=.ptr b.addr) (pt : s.reg 36=.ptr tip.addr)
    (da : HasPayload s.heap a) (db : HasPayload s.heap b) (dt : HasPayload s.heap tip) :
    ∃t,rayCoordinates.exec s=some t ∧ t.heap=s.heap ∧ t.reg 30=.scalar (encode a b tip).x ∧
      t.reg 31=.scalar (encode a b tip).y ∧ t.reg 32=.scalar (encode a b tip).d ∧
      ∀k : Reg,k.val<40 → k∉[4,10,11,12,13,14,15,30,31,32] → t.reg k=s.reg k := by
  let u := ((((((s.put 10 (s.reg 22)).put 11 (s.reg 23)).put 12 (s.reg 36)).put 13 (s.reg 22)).put 14 (s.reg 22)).put 15 (s.reg 22)).put 4 (.scalar 0)
  have start : marshal.exec s=some u := rfl
  have curs : Cursors (coordinates a b tip) 0 u := by
    refine ⟨by change Word.scalar 0=Word.scalar (2*0);norm_num,?_⟩;intro i;fin_cases i <;> first | exact pa | exact pb | exact pt
  have data (i) : HasPayload u.heap (coordinates a b tip i) := by fin_cases i <;> first | exact da | exact db | exact dt
  obtain ⟨v,load_,hv,low,typed⟩ := sample_all _ _ u data curs
  obtain ⟨w,nx,hw,vw,x,kw⟩ := evaluation_exec xNum (by decide) 30 (by decide) typed
  obtain ⟨z,ny,hz,vz,y,kz⟩ := evaluation_exec yNum (by decide) 31 (by decide) vw
  obtain ⟨t,nd,ht,_,den,kt⟩ := evaluation_exec magnitude (by decide) 32 (by decide) vz
  refine ⟨t,by simp [rayCoordinates,Script.exec,start,load_,nx,ny,nd],ht.trans (hz.trans (hw.trans hv)),
    (kt 30 (by decide) (by decide)).trans ((kz 30 (by decide) (by decide)).trans x),
    (kt 31 (by decide) (by decide)).trans y,den,?_⟩
  intro k lt ne
  simp only [List.mem_cons,not_or] at ne
  have keep : u.reg k=s.reg k := by simp [u,Store.put,ne]
  exact (kt k lt (by tauto)).trans ((kz k lt (by tauto)).trans ((kw k lt (by tauto)).trans ((low k lt).trans keep)))

def liveProbe {g left} (xs : Bool→List Cell) := (tipOf (xs (!g)) left).bind (found (xs g))

theorem probe_result (s : Mem) (J : Inputs) (g left : Bool) (gp : GeneralPosition J.points) (dis : exclusive J)
    (xs : Bool→List Cell) (roots : Bool→ℕ) (threads : ∀i,Thread s.heap (roots i) (xs i))
    (pts : ∀i,(xs i).map Cell.point=UpperChain (J.side i).toFinset) (hdr : ∀i,s.reg (header i)=.ptr (roots i))
    (dir : ℕ) (table : s.reg 38=.ptr dir) (cache : Directory s.heap dir xs)
    (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃t,(probeRay g left).exec s=some t ∧ t.heap=s.heap ∧ Ports t (liveProbe (g:=g) (left:=left) xs) ∧
      t.reg 36=word (tipOf (xs (!g)) left) ∧ (t.reg 18=.nil ↔ issued J g left=none) ∧
      ∀k,probeSafe k → k∉[22,23,36] → t.reg k=s.reg k := by
  obtain ⟨u,peek_,heap,cur,pt,held⟩ := peek_exec g left s xs roots dir threads (hdr _) table cache nil_
  have data : ∀c∈tipOf (xs (!g)) left,HasPayload u.heap c := by
    intro c m;apply heap ▸ Chain.hasPayload (threads _).cells
    cases left;exact List.mem_of_mem_getLast? m;exact List.mem_of_mem_head? m
  obtain ⟨t,check,ht,ports,save⟩ := cached_probe_exec u left (xs g) _ (oriented_sort (pts g) true)
    (fun c m => heap ▸ Chain.hasPayload (threads g).cells m) data cur pt ((held 5 (by decide)).trans nil_) ((held 19 (by decide)).trans zero)
  refine ⟨t,by simp [probeRay,Script.exec,peek_,check],ht.trans heap,ports,
    (save 36 (by unfold probeSafe compareSafe triSafe;decide)).trans pt,?_,fun k sk away => (save k sk).trans (held k away)⟩
  rw [ports.1]
  cases h : issued J g left with
  | some z =>
    obtain ⟨tip,a,b,st,sb,_⟩ := (identifies J g left gp dis xs pts z).mp h
    simp [st,sb,word]
  | none =>
    cases tip : tipOf (xs (!g)) left with
    | none => simp [word]
    | some c =>
      cases hit : found (xs g) c with
      | none => simp [word,hit]
      | some ab =>
        have yes := (identifies J g left gp dis xs pts (tagged left ab.1 ab.2 c)).mpr ⟨c,ab.1,ab.2,tip,hit,rfl⟩
        simp [h] at yes

end DCH.Merger.Physical.BridgeCode.RayScan

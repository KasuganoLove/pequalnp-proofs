import BudgetCompute

namespace PEqualNP.Research.NotBudgetComputeFast

open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute

-- Explicit recursors keep the strict kernel computation pattern of the original certificate.
def andFast (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false y x

lemma andFast_eq (x y : Bool) : andFast x y = (x && y) := by cases x <;> rfl

lemma natBeq_eq (a b : Nat) : Nat.beq a b = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp

def whenBudget (budget : Nat) (value : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) value false (Nat.beq budget 0)

lemma whenBudget_eq (budget : Nat) (value : Bool) :
    whenBudget budget value = (decide (0 < budget) && value) := by
  cases budget <;> simp [whenBudget, natBeq_eq]

def reach1NFast (target ngoal budget : Nat) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (whenBudget budget (Nat.beq a.tt ngoal)))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2) t) ws

def reach2NFast (cell target ngoal budget : Nat) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (whenBudget budget (Nat.beq a.tt ngoal)))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (st (Nat.land a.tt b.tt) fun ab =>
         st (Nat.lor a.tt b.tt) fun aob =>
           orB (Nat.beq a.tt target)
           (orB (Nat.beq b.tt target)
           (orB (Nat.beq ab target)
           (orB (Nat.beq aob target)
           (whenBudget budget
             (orB (Nat.beq ab ngoal)
             (orB (Nat.beq aob ngoal)
               (st (Nat.xor cell a.tt) fun na =>
                st (Nat.xor cell b.tt) fun nb =>
                  orB (Nat.beq (Nat.land na b.tt) target)
                  (orB (Nat.beq (Nat.lor na b.tt) target)
                  (orB (Nat.beq (Nat.land a.tt nb) target)
                       (Nat.beq (Nat.lor a.tt nb) target)))))))))))
        (fun c t3 _ => List.rec (motive := fun _ => Bool)
          (st (Nat.land a.tt b.tt) fun ab =>
           st (Nat.lor a.tt b.tt) fun aob =>
             orB (Nat.beq a.tt target)
             (orB (Nat.beq b.tt target)
             (orB (Nat.beq c.tt target)
             (orB (Nat.beq (Nat.land ab c.tt) target)
             (orB (Nat.beq (Nat.lor aob c.tt) target)
             (orB (Nat.beq (Nat.lor ab c.tt) target)
             (orB (Nat.beq (Nat.land aob c.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
                  (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
          (fun _ _ _ => false) t3) t2) t) ws

def stepNFast (strongZero : Bool) (cell target m60 guard nk budget : Nat)
    (next : Nat → Nat → Nat → List W → Bool) (ls pz : Nat) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
  st (Nat.succ nk) fun maxNext =>
    orB (isGoalW target ws)
      (Bool.rec (motive := fun _ => Bool)
        (orB (bOuter cell m60 guard true maxNext sz ls pz (next budget) ws ws [] 0)
          (whenBudget budget
            (st (Nat.sub budget 1) fun remaining =>
              uAux cell m60 guard true maxNext sz ls pz (next remaining) ws ws [] 0)))
        (andFast (Nat.beq (ncuts false ws) m60)
          (bOuter cell m60 guard false maxNext sz ls pz (next budget) ws ws [] 0))
        (orB (Nat.beq sz (Nat.succ maxNext)) (andFast strongZero (Nat.beq budget 0))))

def noptNFast (strongZero : Bool) (cell target ngoal m60 guard : Nat) :
    Nat → Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool)
    (fun _ _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool)
        (fun budget _ _ ws => reach1NFast target ngoal budget ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool)
            (fun budget _ _ ws => reach2NFast cell target ngoal budget ws)
            (fun k2 _ budget => stepNFast strongZero cell target m60 guard (Nat.succ (Nat.succ k2)) budget ih)
            k1) k)

lemma reach1NFast_eq (target ngoal budget : Nat) (ws : List W) :
    reach1NFast target ngoal budget ws = reach1N target ngoal budget ws := by
  cases ws with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => simp [reach1NFast, reach1N, orB_eq, whenBudget_eq, natBeq_eq]
    | cons b rest =>
      cases rest with
      | nil => simp [reach1NFast, reach1N, orB_eq, natBeq_eq]
      | cons c rest => rfl

lemma reach2NFast_eq (cell target ngoal budget : Nat) (ws : List W) :
    reach2NFast cell target ngoal budget ws = reach2N cell target ngoal budget ws := by
  cases ws with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => simp [reach2NFast, reach2N, orB_eq, whenBudget_eq, natBeq_eq]
    | cons b rest =>
      cases rest with
      | nil =>
        simp [reach2NFast, reach2N, st_eq, orB_eq, whenBudget_eq,
          natBeq_eq, Bool.or_assoc]
      | cons c rest =>
        cases rest with
        | nil => simp [reach2NFast, reach2N, st_eq, orB_eq, natBeq_eq, Bool.or_assoc]
        | cons d rest => rfl

lemma stepNFast_eq (strongZero : Bool) (cell target m60 guard nk budget : Nat)
    (next : Nat → Nat → Nat → List W → Bool) (ls pz : Nat) (ws : List W) :
    stepNFast strongZero cell target m60 guard nk budget next ls pz ws =
      stepN strongZero cell target m60 guard nk budget next ls pz ws := by
  simp only [stepNFast, stepN, st_eq, orB_eq, andFast_eq, whenBudget_eq, natBeq_eq, brec,
    Nat.succ_eq_add_one]
  rfl

lemma noptNFast_eq (strongZero : Bool) (cell target ngoal m60 guard : Nat)
    (k budget ls pz : Nat) (ws : List W) :
    noptNFast strongZero cell target ngoal m60 guard k budget ls pz ws =
      noptN strongZero cell target ngoal m60 guard k budget ls pz ws := by
  induction k generalizing budget ls pz ws with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => simpa [noptNFast, noptN] using reach1NFast_eq target ngoal budget ws
    | succ k =>
      cases k with
      | zero => simpa [noptNFast, noptN] using reach2NFast_eq cell target ngoal budget ws
      | succ k =>
        change stepNFast strongZero cell target m60 guard (k + 2) budget
            (noptNFast strongZero cell target ngoal m60 guard (k + 2)) ls pz ws =
          stepN strongZero cell target m60 guard (k + 2) budget
            (noptN strongZero cell target ngoal m60 guard (k + 2)) ls pz ws
        rw [stepNFast_eq]
        have heq : noptNFast strongZero cell target ngoal m60 guard (k + 2) =
            noptN strongZero cell target ngoal m60 guard (k + 2) := by
          funext budget ls pz ws
          exact ih budget ls pz ws
        rw [heq]

end PEqualNP.Research.NotBudgetComputeFast

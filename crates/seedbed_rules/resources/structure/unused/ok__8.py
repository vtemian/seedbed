from alembic import op

revision: str = "2"
down_revision: str | None = "1"
branch_labels = None
depends_on = None


def upgrade():
    op.drop_table("a")


def downgrade():
    op.create_table("a")
